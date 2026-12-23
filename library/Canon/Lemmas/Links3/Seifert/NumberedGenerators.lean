import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Maps
import Canon.Published3.Seifert.Group

/-!
# The group of a closed Seifert fibre space on numbered generators

The official presentation of the fundamental group of a closed Seifert fibre space has generators
with names, that of the classification by groups has numbered ones.  The relations are the same
(`Published3.Seifert.lift_eq_one_iff`), and the groups are isomorphic
(`Published3.Seifert.nonempty_seifertGroup_mulEquiv`).
-/

open NormalSurfaces LowDimensionalTopology.ClosedFibred

namespace Published3.Seifert

/-- The numbered generators and the generators with names. -/
def genEquiv (g r : ℕ) : (ε : Bool) → SeifertClass.Gen ε g r ≃ Generator g r ε
  | true => ⟨Sum.elim .a fun y => cond y.2 (.v y.1) (.u y.1),
      fun | .a i => .inl i | .u j => .inr (j, false) | .v j => .inr (j, true),
      by rintro (i | ⟨j, _ | _⟩) <;> rfl, by rintro (i | j | j) <;> rfl⟩
  | false => ⟨Sum.elim .a fun y => .v y.1, fun | .a i => .inl i | .v j => .inr (j, ()),
      by rintro (i | ⟨j, _⟩) <;> rfl, by rintro (i | j) <;> rfl⟩

variable {ε : Bool} {g r : ℕ} {b : ℤ} {p : Fin r → ℕ × ℤ}

/-- The relators hold in a family of elements exactly when the relations of the numbered generators
do. -/
theorem lift_eq_one_iff {G : Type*} [Group G] (f : Option (Generator g r ε) → G) :
    (∀ w ∈ seifertRelators ε g b p, FreeGroup.lift f w = 1) ↔
      IsSeifertFamily (fun i => (p i).1) (fun i => (p i).2) b
        (f ∘ Option.map (genEquiv g r ε)) := by
  have hconj : ∀ (x h : G) (s : ℤˣ), x⁻¹ * h * x * h ^ (-(s : ℤ)) = 1 ↔
      x * h * x⁻¹ = h ^ (s : ℤ) := by
    intro x h s
    have key : ∀ x : G, x⁻¹ * h * x = h ^ (s : ℤ) → x * h * x⁻¹ = h ^ (s : ℤ) := fun x e => by
      obtain rfl | rfl := Int.units_eq_one_or s
      · rw [Units.val_one, zpow_one] at e ⊢
        nth_rw 1 [← e]
        simp [mul_assoc]
      · rw [Units.val_neg, Units.val_one, zpow_neg_one] at e ⊢
        have e' : h = x⁻¹ * h⁻¹ * x := by simpa [mul_assoc] using (inv_inj.2 e).symm
        nth_rw 1 [e']
        simp [mul_assoc]
    rw [zpow_neg, mul_inv_eq_one]
    exact ⟨key x, fun e => by simpa using key x⁻¹ (by simpa using e)⟩
  have ha : ∀ i, genEquiv g r ε (SeifertClass.cone i) = .a i := by cases ε <;> exact fun i => rfl
  have hs : ∀ x, (genEquiv g r ε x).sign = SeifertClass.baseSign x := by
    cases ε
    · rintro (i | ⟨j, _⟩) <;> rfl
    · rintro (i | ⟨j, _ | _⟩) <;> rfl
  have hw : FreeGroup.lift f (FreeGroup.map some (orbifoldWord g r ε)) =
      (List.ofFn fun i => f (some (genEquiv g r ε (SeifertClass.cone i)))).prod *
        FreeGroup.lift ((f ∘ Option.map (genEquiv g r ε)) ∘ some)
          (SeifertClass.surfaceWord ε g r) := by
    cases ε <;>
      simp [orbifoldWord, SeifertClass.surfaceWord, map_list_prod, List.ofFn_eq_map,
        Function.comp_def] <;> rfl
  have hp : ∀ i, FreeGroup.lift f
      (FreeGroup.of (some (.a i)) ^ (p i).1 * FreeGroup.of none ^ (p i).2) =
        f (some (genEquiv g r ε (SeifertClass.cone i))) ^ (p i).1 * f none ^ (p i).2 := fun i => by
    simp [ha]
  have hx : ∀ x, FreeGroup.lift f ((FreeGroup.of (some x))⁻¹ * FreeGroup.of none *
      FreeGroup.of (some x) * FreeGroup.of none ^ (-(x.sign : ℤ))) = 1 ↔
        f (some x) * f none * (f (some x))⁻¹ = f none ^ (x.sign : ℤ) :=
    fun x => by simpa using hconj (f (some x)) (f none) x.sign
  constructor
  · intro h
    refine ⟨fun a => ?_, ?_, fun i => ?_⟩
    · have := (hx (genEquiv g r ε a)).1 (h _ (Set.mem_insert_of_mem _ (Or.inl ⟨_, rfl⟩)))
      rwa [hs] at this
    · have := h _ (Set.mem_insert _ _)
      rwa [map_mul, hw, map_zpow, FreeGroup.lift_apply_of, zpow_neg, mul_inv_eq_one] at this
    · exact (hp i).symm.trans (h _ (Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)))
  · rintro ⟨h1, h2, h3⟩ w (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
    · rw [map_mul, hw, map_zpow, FreeGroup.lift_apply_of, zpow_neg, mul_inv_eq_one]
      exact h2
    · obtain ⟨a, rfl⟩ := (genEquiv g r ε).surjective x
      rw [hx, hs]
      exact h1 a
    · exact (hp i).trans (h3 i)

/-- The group with the named generators is the one with the numbered generators. -/
theorem nonempty_seifertGroup_mulEquiv :
    Nonempty (SeifertClass.SeifertGroup ε g (fun i => (p i).1) (fun i => (p i).2) b ≃*
      SeifertGroup ε g b p) := by
  have hA := (lift_eq_one_iff (PresentedGroup.of (rels := seifertRelators ε g b p))).1 fun w hw =>
    (DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift PresentedGroup.of)
      (PresentedGroup.mk (seifertRelators ε g b p)) fun _ => FreeGroup.lift_apply_of) w).trans
        (PresentedGroup.one_of_mem hw)
  have hC := (lift_eq_one_iff (ε := ε) (g := g) (b := b) (p := p) (PresentedGroup.of
    (rels := SeifertClass.seifertRels ε g (fun i => (p i).1) (fun i => (p i).2) b) ∘
      Option.map (genEquiv g r ε).symm)).2 (by
        rw [Function.comp_assoc, Option.map_comp_map, Equiv.symm_comp_self, Option.map_id]
        exact isSeifertFamily_of)
  refine ⟨hA.hom.toMulEquiv (PresentedGroup.toGroup hC) (PresentedGroup.ext fun x => ?_)
    (PresentedGroup.ext fun x => ?_)⟩
  · rw [MonoidHom.comp_apply, hA.hom_of]
    refine (PresentedGroup.toGroup.of hC).trans ?_
    obtain _ | x := x <;> simp
  · rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
    refine (hA.hom_of _).trans ?_
    obtain _ | x := x <;> simp

end Published3.Seifert
