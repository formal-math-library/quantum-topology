/-
Listed presentations of the groups of closed Seifert fibre spaces.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Code
import Canon.Lemmas.Links3.Proofs.Seifert.SeifertGroup

/-!
# The listed presentation of a Seifert group

The proofs that decide isomorphism write the fundamental group of a closed Seifert fibre space as a
list of relators in numbered generators.  The group of this list is the official one: the fibre has
the number `0`, and the other generators follow in their order.

## Main result

* `Published3.Links.ListedSeifert.exists_presentation_equiv`: the isomorphism.
-/

namespace Published3.Links.ListedSeifert

open LowDimensionalTopology LowDimensionalTopology.ClosedFibred NormalSurfaces Published3.Seifert SeifertPresentation

/-- The number of an official generator: `h`, `a₁, …, a_r` and then `u₁, v₁, …, u_g, v_g` for an
orientable base and `v₁, …, v_g` for one that is not. -/
def number (g r : ℕ) : (ε : Bool) → Option (Generator g r ε) → ℕ
  | _, none => 0
  | _, some (.a i) => i + 1
  | true, some (.u j) => r + 2 * j + 1
  | true, some (.v j) => r + 2 * j + 2
  | false, some (.v j) => r + j + 1

/-- The proofs number the generators in the same way. -/
theorem number_map {ε : Bool} {g r : ℕ} (x : Option (SeifertClass.Gen ε g r)) :
    number g r ε (x.map (generatorEquiv g r ε)) = letterIndex ε g r x := by
  cases ε
  · rcases x with _ | i | ⟨j, _⟩
    · rfl
    · rfl
    · change r + (j : ℕ) + 1 = _
      simp [letterIndex, SeifertClass.genIndex, SeifertClass.condEquiv, finProdFinEquiv]
  · rcases x with _ | i | ⟨j, _ | _⟩ <;>
      simp [number, generatorEquiv, letterIndex, SeifertClass.genIndex, SeifertClass.condEquiv,
        finProdFinEquiv, finTwoEquiv]
    all_goals omega

/-- **The group of the listed presentation is the official group** with the invariants of the code,
and the generators correspond in their order. -/
theorem exists_presentation_equiv (c : SeifertCode) :
    ∃ φ : SeifertGroup c.1.1 c.1.2 c.2.2 c.2.1.get ≃* listedGroup (presentation c),
      ∀ x, φ (PresentedGroup.of x) = PresentedGroup.of (number _ _ _ x) := by
  obtain ⟨⟨ε, g⟩, L, b⟩ := c
  let P := presentation ((ε, g), L, b)
  let I := ofCode ((ε, g), L, b)
  have hF : IsSeifertFamily I.mult I.twist I.obstruction
      (Sol.gen P ∘ letterIndex ε g L.length) :=
    (presentation_relators_iff ((ε, g), L, b) (Sol.gen P)).1 fun _ h => Sol.eval_gen_relator h
  have hinj := letterIndex_injective (ε := ε) (g := g) (r := L.length)
  let v : Option (SeifertClass.Gen ε g L.length) → I.group := PresentedGroup.of
  have hv : Function.extend (letterIndex ε g L.length) v 1 ∘ letterIndex ε g L.length = v :=
    funext fun a => hinj.extend_apply _ _ a
  obtain ⟨ψ, hψ⟩ := Sol.exists_hom_of_eval (P := P) (Function.extend (letterIndex ε g L.length) v 1)
    (fun k hk => Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
      (letterIndex_lt a).not_ge (ha ▸ hk))
    ((presentation_relators_iff ((ε, g), L, b) _).2 (by rw [hv]; exact isSeifertFamily_of))
  let φ : I.group ≃* listedGroup P := hF.hom.toMulEquiv ψ
    (PresentedGroup.ext fun a => by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, hF.hom_of, Function.comp_apply, hψ,
        hinj.extend_apply])
    (Sol.hom_ext_gen fun k hk => by
      obtain ⟨a, rfl⟩ := exists_letterIndex_eq (ε := ε) (g := g) (r := L.length) hk
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, hψ, hinj.extend_apply, hF.hom_of]
      rfl)
  refine ⟨(seifertGroupEquiv ε g I.mult I.twist I.obstruction).symm.trans φ, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (Equiv.optionCongr (generatorEquiv g L.length ε)).surjective x
  have hy := (seifertGroupEquiv ε g I.mult I.twist I.obstruction).symm_apply_eq.2
    (seifertGroupEquiv_of I.mult I.twist I.obstruction y).symm
  refine (congrArg φ hy).trans ((hF.hom_of y).trans ?_)
  exact congrArg PresentedGroup.of (number_map y).symm

end Published3.Links.ListedSeifert
