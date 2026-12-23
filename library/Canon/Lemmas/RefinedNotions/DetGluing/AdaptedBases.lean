/-
Bases that are adapted to the Mayer–Vietoris sequence of a glued surface exist.
-/
import Canon.Lemmas.RefinedNotions.DetGluing.Ladder
import Canon.Lemmas.RefinedNotions.DetGluing.Sequence
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.AbsoluteLine
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.GluedBases

/-!
# Bases that are adapted to the Mayer–Vietoris sequence exist

## Main statements

* `RefinedNotions.DetGluing.exists_mayerVietorisBases`
* `RefinedNotions.DetGluing.exists_isSplit`
* `RefinedNotions.DetGluing.IsMayerVietoris.unique`
-/

open AlgebraicTopology Function Module Set StatementNotions.OpenModuli
open scoped TensorProduct

universe u v

noncomputable section

namespace RefinedNotions.DetGluing

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}
  {f : C(S, Z)} {g : C(T, Z)} {k : C(A, T)}

theorem pullback_comp_toUnion (h : IsPairGluing A ∅ ∅ f g) (n : ℕ) (z : Cohomology Z n) :
    relativeCohomology.map ℤ ℤ n (toUnion ∅ g) h.mapsTo_toUnion (relativeCohomology.map ℤ ℤ n
      ((ContinuousMap.id Z).restrict (∅ ∪ range g)) (mapsTo_preimage _ _) z) = pullback n g z :=
  h.map_toUnion_map n z

theorem exact_pullback (h : IsPairGluing A ∅ ∅ f g) {n : ℕ} (hn : n < 2) :
    Exact (relativeCohomology.map ℤ ℤ n (.id Z) (mapsTo_empty _ (∅ ∪ range g))) (pullback n g) := by
  refine fun z => ⟨fun hz => ?_, ?_⟩
  · rw [← pullback_comp_toUnion h] at hz
    exact relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℤ ℤ n _ _ z
      ((h.bijective_map_toUnion n hn).1 (hz.trans (map_zero _).symm))
  · rintro ⟨w, rfl⟩
    rw [← pullback_comp_toUnion h]
    exact (congrArg _ (relativeCohomology.map_restrict_map_id ℤ ℤ n _ _ w)).trans (map_zero _)

/-- The exact sequences of the pairs of `Z` and `T` and of `S` and `A`. -/
def ladder (h : IsPairGluing A ∅ ∅ f g) (hk : ∀ a, g (k a) = f a)
    (hA : Subsingleton (Cohomology A 1)) :
    Ladder ℤ (relativeCohomology ℤ Z ℤ (∅ ∪ range g) 0) (Cohomology Z 0) (Cohomology T 0)
      (relativeCohomology ℤ Z ℤ (∅ ∪ range g) 1) (Cohomology Z 1) (Cohomology T 1)
      (relativeCohomology ℤ S ℤ A 0) (Cohomology S 0) (Cohomology A 0)
      (relativeCohomology ℤ S ℤ A 1) (Cohomology S 1) where
  i₀ := relativeCohomology.map ℤ ℤ 0 (.id Z) (mapsTo_empty _ _)
  r₀ := pullback 0 g
  c := relativeCohomology.connecting ℤ ℤ (∅ ∪ range g) (Subtype.val ⁻¹' ∅) 0 ∘ₗ
    (LinearEquiv.ofBijective _ (h.bijective_map_toUnion 0 two_pos)).symm.toLinearMap
  i₁ := relativeCohomology.map ℤ ℤ 1 (.id Z) (mapsTo_empty _ _)
  r₁ := pullback 1 g
  j₀ := relativeCohomology.map ℤ ℤ 0 (.id S) (mapsTo_empty _ _)
  s₀ := pullback 0 ((ContinuousMap.id S).restrict A)
  e := relativeCohomology.connecting ℤ ℤ A ∅ 0
  j₁ := relativeCohomology.map ℤ ℤ 1 (.id S) (mapsTo_empty _ _)
  a₀ := .ofBijective _ (h.bijective_map_left 0 two_pos)
  b₀ := pullback 0 f
  k := pullback 0 k
  a₁ := .ofBijective _ (h.bijective_map_left 1 one_lt_two)
  b₁ := pullback 1 f
  b₀_i₀ x := map_map_eq (i := f) (f := .id Z) (f' := .id S) (j := f) _ _ _ _ rfl x
  s₀_b₀ x := map_map_eq (i := (ContinuousMap.id S).restrict A) (f := f) (f' := k) (j := g) _ _ _ _
    (ContinuousMap.ext fun a => (hk a).symm) x
  a₁_c x := by
    obtain ⟨u, rfl⟩ := (LinearEquiv.ofBijective _ (h.bijective_map_toUnion 0 two_pos)).surjective x
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    refine (relativeCohomology.map_connecting ℤ ℤ f h.mapsTo_left
      (StatementNotions.OpenModuli.restrictPair f h.mapsTo_left) (fun _ => rfl) (mapsTo_empty _ _) 0
      u).trans (congrArg _ ?_)
    refine .trans ?_ (relativeCohomology.map_map ℤ ℤ 0 (toUnion ∅ g) k _ _ u
      (mapsTo_empty _ _)).symm
    exact LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 0 _ _
      (ContinuousMap.ext fun a => Subtype.ext (hk a).symm)) u
  b₁_i₁ x := map_map_eq (i := f) (f := .id Z) (f' := .id S) (j := f) _ _ _ _ rfl x
  injective_j₀ := (injective_iff_map_eq_zero _).2 fun w hw => (relH0Equiv _).map_eq_zero_iff.1
    (Subtype.ext (Subtype.ext (funext fun z => congrArg (fun c : relFunctions (∅ : Set S) => c.1 z)
      ((relH0Equiv_map w).symm.trans (congrArg (fun c => (relH0Equiv ∅ c).1) hw)))))
  exact_i₀ := exact_pullback h two_pos
  exact_r₀ t := by
    obtain ⟨u, rfl⟩ := (LinearEquiv.ofBijective _ (h.bijective_map_toUnion 0 two_pos)).surjective t
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    refine ⟨fun hu => ?_, ?_⟩
    · obtain ⟨z, rfl⟩ := relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero ℤ ℤ 0
        (empty_subset _) (mapsTo_preimage _ _) u hu
      exact ⟨z, (pullback_comp_toUnion h 0 z).symm⟩
    · rintro ⟨z, hz⟩
      rw [← pullback_comp_toUnion h] at hz
      obtain rfl := (h.bijective_map_toUnion 0 two_pos).1 hz
      exact relativeCohomology.connecting_map_restrict ℤ ℤ 0 _ z
  exact_c x := by
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℤ ℤ 0 _ x hx
      exact ⟨LinearEquiv.ofBijective _ (h.bijective_map_toUnion 0 two_pos) u, by simp⟩
    · rintro ⟨t, rfl⟩
      exact relativeCohomology.map_id_connecting ℤ ℤ 0 _ _
  exact_i₁ := exact_pullback h one_lt_two
  surjective_r₁ t := by
    obtain ⟨c, hc⟩ := Submodule.mkQ_surjective _ (relH1Equiv ∅ t)
    obtain ⟨c, rfl⟩ := h.isShortExact.surjective₁ c
    obtain ⟨z, hz⟩ := (relH1Equiv ∅).surjective (Submodule.mkQ _ c)
    exact ⟨z, (relH1Equiv ∅).injective ((relH1Equiv_map hz.symm).symm.trans hc)⟩
  exact_j₀ x := by
    refine ⟨fun hx => relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℤ ℤ (T := ∅) 0
      (mapsTo_empty _ _) (mapsTo_preimage _ _) x hx, ?_⟩
    rintro ⟨w, rfl⟩
    exact relativeCohomology.map_restrict_map_id ℤ ℤ (T := ∅) 0 _ (mapsTo_preimage _ _) w
  exact_s₀ x := by
    refine ⟨fun hx => relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero ℤ ℤ (T := ∅) 0
      (empty_subset _) (mapsTo_preimage _ _) x hx, ?_⟩
    rintro ⟨w, rfl⟩
    exact relativeCohomology.connecting_map_restrict ℤ ℤ (T := ∅) 0 (mapsTo_preimage _ _) w
  exact_e x := by
    refine ⟨fun hx => relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℤ ℤ (T := ∅) 0
      (mapsTo_empty _ _) x hx, ?_⟩
    rintro ⟨w, rfl⟩
    exact relativeCohomology.map_id_connecting ℤ ℤ (T := ∅) 0 _ w
  surjective_j₁ x := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℤ ℤ (T := ∅) 1
    (mapsTo_empty _ _) (mapsTo_preimage _ _) x (hA.elim _ _)

/-- The Mayer–Vietoris sequence has adapted bases. -/
theorem exists_mayerVietorisBases (h : IsPairGluing A ∅ ∅ f g) (hk : ∀ a, g (k a) = f a)
    (hA : Subsingleton (Cohomology A 1)) [Module.Finite ℤ (Cohomology S 0)]
    [Module.Finite ℤ (Cohomology T 0)] [Module.Finite ℤ (Cohomology Z 0)]
    [Module.Finite ℤ (Cohomology A 0)] [Module.Finite ℤ (Cohomology Z 1)] :
    ∃ m l r e, Nonempty (MayerVietorisBases f g k m l r e) := by
  let L := ladder h hk hA
  obtain ⟨m, l, r, e, o, x, x', y, y', z, z', h₁, h₂, h₃, h₄, -⟩ := exists_bases_of_exact
    (C₁ := PUnit) (g₁ := 0) L.injective L.exact_zero L.exact_connecting L.exact_one
    (fun t => ⟨fun _ => L.surjective t, fun _ => rfl⟩) fun _ => ⟨0, rfl⟩
  obtain rfl : o = 0 := Fin.equiv_iff_eq.1 ⟨y'.indexEquiv (.empty PUnit)⟩
  exact ⟨m, l, r, e, ⟨{
    whole₀ := x
    pieces₀ := z
    common := y
    whole₁ := x'
    pieces₁ := z'
    restrict₀ := h₁
    difference := h₂
    connecting := fun i => ⟨h.mapsTo_left, _,
      (LinearEquiv.ofBijective _ (h.bijective_map_left 1 one_lt_two)).apply_symm_apply _, h₃ i⟩
    restrict₁ := h₄ }⟩⟩

/-- After a change of the sign of one vector, bases of two groups give the same generator of the
determinant of the sum as a given basis. -/
theorem exists_isSplit {V W : Type u} [AddCommGroup V] [AddCommGroup W] {m n k : ℕ}
    (t : Basis (Fin m) ℤ V) (s : Basis (Fin n) ℤ W) (x : Basis (Fin k) ℤ (V × W)) :
    ∃ (t' : Basis (Fin m) ℤ V) (s' : Basis (Fin n) ℤ W), IsSplit t' s' x := by
  obtain rfl : m + n = k :=
    Fin.equiv_iff_eq.1 ⟨((t.prod s).reindex finSumFinEquiv).indexEquiv x⟩
  have hu := ((t.prod s).reindex finSumFinEquiv).isUnit_det x
  obtain h | h := Int.isUnit_iff.1 hu
  · exact ⟨t, s, rfl, h⟩
  obtain ⟨i⟩ : Nonempty (Fin m ⊕ Fin n) := by
    by_contra hi
    have := not_nonempty_iff.1 hi
    have := finSumFinEquiv.symm.isEmpty (β := Fin m ⊕ Fin n) (α := Fin (m + n))
    rw [Basis.det_isEmpty] at h
    simp at h
  let w : Fin m ⊕ Fin n → ℤˣ := update 1 i (-1)
  have key : ((t.unitsSMul (w ∘ .inl)).prod (s.unitsSMul (w ∘ .inr))).reindex finSumFinEquiv =
      ((t.prod s).reindex finSumFinEquiv).unitsSMul (w ∘ finSumFinEquiv.symm) :=
    Basis.eq_of_apply_eq fun j => by
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      rcases j with j | j <;> simp [Basis.unitsSMul_apply, Units.smul_def]
  refine ⟨t.unitsSMul (w ∘ .inl), s.unitsSMul (w ∘ .inr), rfl, ?_⟩
  change (((t.unitsSMul (w ∘ .inl)).prod (s.unitsSMul (w ∘ .inr))).reindex finSumFinEquiv).det x = 1
  have hw : ∏ j, (w ∘ finSumFinEquiv.symm) j = -1 :=
    (Equiv.prod_comp finSumFinEquiv.symm w).trans (by simp [w, Finset.prod_update_of_mem])
  rw [key, Basis.det_unitsSMul, hw, AlternatingMap.smul_apply, h]
  simp

variable {K : Type v} [CommRing K] {d : ℤ} {B : Set T} {C : Set Z}

/-- There is at most one isomorphism of determinant lines that the Mayer–Vietoris sequence gives. -/
theorem IsMayerVietoris.unique
    {φ φ' : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C}
    (hφ : IsMayerVietoris f g φ) (hφ' : IsMayerVietoris f g φ') (h : IsPairGluing A ∅ ∅ f g)
    (hk : ∀ a, g (k a) = f a) (hA : Subsingleton (Cohomology A 1)) (hB : MapsTo g B C)
    (hBC : Bijective (pullback 0 (StatementNotions.OpenModuli.restrictPair g hB)))
    [Module.Finite ℤ (Cohomology S 0)] [Module.Finite ℤ (Cohomology T 0)]
    [Module.Finite ℤ (Cohomology Z 0)] [Module.Finite ℤ (Cohomology A 0)]
    [Module.Finite ℤ (Cohomology C 0)] [Module.Finite ℤ (Cohomology S 1)]
    [Module.Finite ℤ (Cohomology T 1)] [Module.Finite ℤ (Cohomology Z 1)] : φ = φ' := by
  obtain ⟨m, l, r, e, ⟨x⟩⟩ := exists_mayerVietorisBases h hk hA
  obtain ⟨t₀, s₀, h₀⟩ := exists_isSplit (Module.finBasis ℤ (Cohomology T 0))
    (Module.finBasis ℤ (Cohomology S 0)) x.pieces₀
  obtain ⟨t₁, s₁, h₁⟩ := exists_isSplit (Module.finBasis ℤ (Cohomology T 1))
    (Module.finBasis ℤ (Cohomology S 1)) x.pieces₁
  have c := Module.finBasis ℤ (Cohomology C 0)
  let b := c.map (.ofBijective _ hBC)
  exact LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun t s => linePower.ext_apply
    ((x.whole₀.prod c).reindex finSumFinEquiv) x.whole₁
    ((hφ x t₀ t₁ s₀ s₁ b c hB hk h₀ h₁ (fun _ => rfl) t s).trans
      (hφ' x t₀ t₁ s₀ s₁ b c hB hk h₀ h₁ (fun _ => rfl) t s).symm))

end RefinedNotions.DetGluing
