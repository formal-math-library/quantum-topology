import Canon.Lemmas.Topology.ClassifyingSpaceBar

/-!
# Points of the classifying space of a group

* Two points of the universal space have the same image in the classifying space `BG = EG / G`
  exactly when a group element carries one to the other
  (`ClassifyingSpace.proj_eq_proj_iff_exists_smul`).
* The loops `[g]` of `BG` are pairwise distinct away from their end points
  (`ClassifyingSpace.eq_of_bar_singleton_eq`), and the classifying space of a trivial group is a
  point.
* Every point of `BG` lies on the image of a simplex of `EG`, all the vertices of `EG` have the
  same image, and a simplex is path connected: so any two points of `BG` are joined by a path
  (`ClassifyingSpace.joined`).
-/

universe u

namespace ClassifyingSpace

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A point of the universal space and its translates have the same image in the classifying
space. -/
theorem proj_smul (a : G) (p : UniversalSpace G) : proj G (a • p) = proj G p :=
  Quotient.sound ⟨a, rfl⟩

/-- Two points of the universal space have the same image in the classifying space exactly
when a group element carries one to the other. -/
theorem proj_eq_proj_iff_exists_smul (x y : UniversalSpace G) :
    proj G x = proj G y ↔ ∃ a : G, a • x = y := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Quotient.exact h
    exact ⟨a⁻¹, by rw [← ha, inv_smul_smul]⟩
  · rintro ⟨a, rfl⟩
    exact (proj_smul a x).symm

/-- Every point of the classifying space is the image of a point of a simplex of the universal
space. -/
theorem exists_proj_simplex_eq (p : ClassifyingSpace G) :
    ∃ (n : ℕ) (σ : Fin (n + 1) → G) (x : stdSimplex ℝ (Fin (n + 1))),
      proj G (UniversalSpace.simplex σ x) = p := by
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective p
  obtain ⟨n, σ, x, rfl⟩ := UniversalSpace.exists_mk_eq q
  exact ⟨n, σ, x, rfl⟩

/-- The vertices of all simplices of the universal space have the same image in the classifying
space. -/
theorem proj_simplex_vertex {m n : ℕ} (σ : Fin (m + 1) → G) (τ : Fin (n + 1) → G)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    proj G (UniversalSpace.simplex σ (stdSimplex.vertex i)) =
      proj G (UniversalSpace.simplex τ (stdSimplex.vertex j)) := by
  have key : ∀ {k : ℕ} (ρ : Fin (k + 1) → G) (l : Fin (k + 1)),
      UniversalSpace.simplex ρ (stdSimplex.vertex l) =
        UniversalSpace.simplex (fun _ : Fin 1 ↦ ρ l) (stdSimplex.vertex 0) := by
    intro k ρ l
    have e := UniversalSpace.mk_comp (⟨fun _ ↦ l, fun _ _ _ ↦ le_rfl⟩ : Fin 1 →o Fin (k + 1)) ρ
      (stdSimplex.vertex 0)
    rw [show stdSimplex.map (⟨fun _ ↦ l, fun _ _ _ ↦ le_rfl⟩ : Fin 1 →o Fin (k + 1))
      (stdSimplex.vertex (0 : Fin 1)) = (stdSimplex.vertex l : stdSimplex ℝ (Fin (k + 1))) from
      stdSimplex.map_vertex _ _] at e
    exact e.symm
  rw [key σ i, key τ j, ← proj_smul (τ j * (σ i)⁻¹)]
  refine congrArg (proj G) (congrArg (fun ρ ↦ UniversalSpace.simplex ρ (stdSimplex.vertex 0)) ?_)
  funext _
  rw [inv_mul_cancel_right]

/-- The simplex `[g₁ | ⋯ | gₙ]` of the classifying space is carried by the map of a
homomorphism `f` to the simplex `[f g₁ | ⋯ | f gₙ]`. -/
theorem map_bar_apply {H : Type u} [Group H] [TopologicalSpace H] (f : G →ₜ* H) {n : ℕ}
    (g : Fin n → G) (x : stdSimplex ℝ (Fin (n + 1))) : map f (bar g x) = bar (f ∘ g) x := by
  change proj H (UniversalSpace.mk ⟨n, f ∘ Fin.partialProd g, x⟩) =
    proj H (UniversalSpace.mk ⟨n, Fin.partialProd (f ∘ g), x⟩)
  rw [Fin.comp_partialProd]

/-- The classifying space of a trivial group is a point. -/
instance instSubsingleton [Subsingleton G] : Subsingleton (ClassifyingSpace G) := by
  have key : ∀ (k : ℕ) (σ : Fin (k + 1) → G) (x : stdSimplex ℝ (Fin (k + 1))),
      proj G (UniversalSpace.simplex σ x) =
        proj G (UniversalSpace.mk ⟨0, fun _ ↦ 1, (default : stdSimplex ℝ (Fin 1))⟩) :=
    fun k σ x ↦ by
      change proj G (UniversalSpace.mk ⟨k, σ, x⟩) = _
      rw [Subsingleton.elim σ (fun _ ↦ 1),
        UniversalSpace.mk_const 1 x (default : stdSimplex ℝ (Fin 1))]
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨m, σ, x, rfl⟩ := exists_proj_simplex_eq p
  obtain ⟨n, τ, y, rfl⟩ := exists_proj_simplex_eq q
  rw [key, key]

/-- Away from their end points, the loops `[g]` and `[k]` of the classifying space meet only if
`g = k`. -/
theorem eq_of_bar_singleton_eq {g k : G} {x : stdSimplex ℝ (Fin 2)} (h0 : 0 < x 0)
    (h1 : 0 < x 1) (e : bar ![g] x = bar ![k] x) : g = k := by
  classical
  have hP : ∀ l : G, Fin.partialProd ![l] = ![1, l] := fun l ↦ funext fun i ↦ by
    fin_cases i
    · exact Fin.partialProd_zero _
    · change Fin.partialProd ![l] (Fin.succ 0) = l
      rw [Fin.partialProd_succ, Fin.castSucc_zero, Fin.partialProd_zero, one_mul]
      rfl
  obtain ⟨a, ha⟩ := (proj_eq_proj_iff_exists_smul _ _).1 e
  have hf : stdSimplex.firstPos x = 0 :=
    le_antisymm (stdSimplex.firstPos_le h0) (Fin.zero_le _)
  have hl := congrArg UniversalSpace.leading ha
  rw [UniversalSpace.leading_smul] at hl
  change a * Fin.partialProd ![g] (stdSimplex.firstPos x) =
    Fin.partialProd ![k] (stdSimplex.firstPos x) at hl
  rw [hf, Fin.partialProd_zero, Fin.partialProd_zero, mul_one] at hl
  rw [hl, one_smul] at ha
  have hw := congrArg (fun p ↦ UniversalSpace.weight p g) ha
  change UniversalSpace.weight (UniversalSpace.mk ⟨1, Fin.partialProd ![g], x⟩) g =
    UniversalSpace.weight (UniversalSpace.mk ⟨1, Fin.partialProd ![k], x⟩) g at hw
  rw [UniversalSpace.weight_mk, UniversalSpace.weight_mk, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_two, Fin.sum_univ_two, hP, hP] at hw
  by_contra hne
  have e1 : (![1, g] : Fin 2 → G) 1 = g := rfl
  have e2 : (![1, k] : Fin 2 → G) 1 = k := rfl
  have e3 : (![1, g] : Fin 2 → G) 0 = 1 := rfl
  have e4 : (![1, k] : Fin 2 → G) 0 = 1 := rfl
  rw [e1, e2, e3, e4, if_pos rfl, if_neg (Ne.symm hne)] at hw
  linarith

/-- Any two points of the classifying space are joined by a path. -/
theorem joined (p q : ClassifyingSpace G) : Joined p q := by
  obtain ⟨m, σ, x, rfl⟩ := exists_proj_simplex_eq p
  obtain ⟨n, τ, y, rfl⟩ := exists_proj_simplex_eq q
  have h1 : Joined (proj G (UniversalSpace.simplex σ x))
      (proj G (UniversalSpace.simplex σ (stdSimplex.vertex 0))) :=
    ⟨((PathConnectedSpace.joined x (stdSimplex.vertex 0)).some).map
      ((proj G).comp (UniversalSpace.simplex σ)).continuous⟩
  have h2 : Joined (proj G (UniversalSpace.simplex τ (stdSimplex.vertex 0)))
      (proj G (UniversalSpace.simplex τ y)) :=
    ⟨((PathConnectedSpace.joined (stdSimplex.vertex 0) y).some).map
      ((proj G).comp (UniversalSpace.simplex τ)).continuous⟩
  rw [proj_simplex_vertex σ τ 0 0] at h1
  exact h1.trans h2

/-- The classifying space `ClassifyingSpace G` is path connected. -/
instance instPathConnectedSpace : PathConnectedSpace (ClassifyingSpace G) :=
  ⟨⟨proj G (UniversalSpace.simplex (fun _ : Fin 1 ↦ (1 : G)) (stdSimplex.vertex 0))⟩, joined⟩

end ClassifyingSpace
