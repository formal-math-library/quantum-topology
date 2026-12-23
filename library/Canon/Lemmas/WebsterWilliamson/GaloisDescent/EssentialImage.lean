import Canon.Lemmas.WebsterWilliamson.GaloisDescent.FrobeniusCoverings
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.InverseImageExact
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.LargerFields

/-!
# The Weil sheaves that come from the base field

Let `k` be a finite field with algebraic closure `F`. A Weil sheaf comes from a system of sheaves
over `k` if and only if the Galois group acts continuously: a power of the Frobenius automorphism
fixes each section over the extension of scalars of a scheme over `k`.

## Main definition

* `WebsterWilliamson.QuotientStack.HasPeriodicSections W`

## Main result

* `WebsterWilliamson.QuotientStack.mem_essImage_toWeilSheaf_iff`
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale chartImage invariants Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

variable (S F R) in
omit [S.IsAlgebraic] in
/-- The Galois group acts continuously on the sections of a Weil sheaf: a power of the Frobenius
automorphism fixes each section over the extension of scalars of a scheme over `k`. -/
def HasPeriodicSections : ObjectProperty (WeilSheaf S F R) := fun W ↦
  ∀ (m : ℕ) (q : LisseEtale S k) (s : W.obj.obj (op (q.extend F m))),
    ∃ n > 0, W.obj.map (extendFrobenius F m q (n : ℕ)).op s = s

/-- The inverse image of a system of sheaves over `k` has periodic sections. -/
theorem hasPeriodicSections_toWeilSheaf
    (K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)) :
    HasPeriodicSections S F R ((toWeilSheaf S F R).obj K) := fun m q s ↦ by
  obtain ⟨T, hT, h⟩ := exists_pull_unit_eq s
  obtain ⟨ι, _, P, f, hf, hf', hcov⟩ := exists_finite_etale_cover hT
  have := Fintype.ofFinite ι
  choose M t ht using fun a ↦ h (P a) (f a) (hf a)
  choose d hd h' using fun a ↦ exists_comp_extendFrobenius_eq (f a) (M a)
  refine ⟨∏ a, d a, Finset.prod_pos fun a _ ↦ hd a,
    section_ext _ (generate_ofArrows_mem hf' hcov) ?_⟩
  rintro Q _ ⟨_, u, _, ⟨a⟩, rfl⟩
  obtain ⟨ψ, hψ, hψ'⟩ := h' a _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)) 1
  rw [one_mul] at hψ'
  let V := ((toWeilSheaf S F R).obj K).obj
  have e : V.map (f a).op (V.map (extendFrobenius F m q (∏ a, d a : ℕ)).op s) =
      V.map (f a).op s := by
    rw [← ModuleCat.comp_apply, ← V.map_comp, ← op_comp, hψ', op_comp, V.map_comp,
      ModuleCat.comp_apply, ← ht, map_pull]
    congr 2
  rw [op_comp, V.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply, e]

variable [IsAlgClosed F] {W : WeilSheaf S F R}

/-- If a Weil sheaf has periodic sections, then every section over a chart comes from a model. -/
theorem HasPeriodicSections.exists_pull_eq (hW : HasPeriodicSections S F R W) {P : Chart S F}
    (c : W.obj.obj (op P)) :
    ∃ (M : P.Model) (s : invariants W.obj P.level M.scheme), pull M.hom le_rfl s = c := by
  obtain ⟨M⟩ := Chart.nonempty_model P
  have hn₀ : 0 < Module.finrank k M.field := Module.finrank_pos
  obtain ⟨y, hy⟩ := (M.bijective_map_extendHom W).2 (Pi.single ⟨0, hn₀⟩ c)
  obtain ⟨n, hn, hy'⟩ := hW _ _ y
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨M', b, -, hb, hM'⟩ := M.exists_finrank_eq n
  obtain ⟨ψ, hψ, hψ'⟩ := M'.exists_frobenius 1
  rw [one_mul] at hψ
  refine ⟨M', M'.exists_pull_eq hψ hψ' ?_⟩
  have hψ₀ : (Chart.toAffine S F).map ψ ≫ M.hom = M.hom := by
    rw [← hb, ← Category.assoc, hψ']
  have hc : W.obj.map (extendHom M.hom 0 (le_refl P.level)).op y = c :=
    (congrFun hy ⟨0, hn₀⟩).trans (Pi.single_eq_same ..)
  have e : ψ ≫ extendHom M.hom 0 (le_refl P.level) =
      extendHom M.hom 0 (le_refl P.level) ≫ extendFrobenius F P.level M.scheme
        (Module.finrank k M.field * (n : ℤ)) := by
    rw [Chart.Model.comp_extendHom hψ₀, hψ, hM']
    exact extend_hom_ext (by simp [Chart.power_comp]) (by simp)
  rw [← hc, ← ModuleCat.comp_apply, ← W.obj.map_comp, ← op_comp, e, op_comp, W.obj.map_comp,
    ModuleCat.comp_apply, map_extendFrobenius_mul hy']

/-- A Weil sheaf with periodic sections is the inverse image of the sections that the Frobenius
automorphism fixes. -/
theorem HasPeriodicSections.isIso_counit_app (hW : HasPeriodicSections S F R W) :
    IsIso ((toWeilSheafAdjunction S F R).counit.app W) := by
  let K := (fixedSections S F R).obj W
  let e := Equiv.ofBijective _ (bijective_toFixedSections (K := K) (W := W))
  let g := e.symm (𝟙 K)
  have hg : toFixedSections g = 𝟙 K := e.apply_symm_apply (𝟙 K)
  have h₁ {P : Chart S F} {q : LisseEtale S k}
      (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q) (s : invariants W.obj P.level q) :
      g.app (op P) (chartImage.mk (K ⋙ sheafToPresheaf _ _) a le_rfl s) = pull a le_rfl s :=
    (pull_fix g a le_rfl s).symm.trans
      congr(pull a le_rfl ((($hg).app (op P.level)).hom.app (op q) s))
  have (P : (Chart S F)ᵒᵖ) : IsIso (g.app P) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨M, s, rfl⟩ := chartImage.exists_mk_eq (K := K ⋙ sheafToPresheaf _ _) rfl x
      have hs : s = 0 := M.ext_of_pull (V := W) rfl (s := s) (t := 0)
        ((h₁ M.hom s).symm.trans (hx.trans (map_zero _).symm))
      rw [hs, map_zero]
    · obtain ⟨M, s, rfl⟩ := hW.exists_pull_eq c
      exact ⟨_, h₁ M.hom s⟩
  have : IsIso g := NatIso.isIso_of_isIso_app g
  have h₂ : (toWeilSheafAdjunction S F R).counit.app W =
      ((sheafificationAdjunction (etaleTopology S F) _).homEquiv _ W).symm g := rfl
  rw [h₂, Adjunction.homEquiv_counit]
  exact IsIso.comp_isIso' (Functor.map_isIso _ g) inferInstance

/-- A Weil sheaf comes from a system of sheaves over `k` if and only if it has periodic sections. -/
theorem mem_essImage_toWeilSheaf_iff :
    (toWeilSheaf S F R).essImage W ↔ HasPeriodicSections S F R W := by
  refine ⟨fun ⟨K, ⟨e⟩⟩ m q s ↦ ?_, fun hW ↦ ⟨_, ⟨@asIso _ _ _ _ _ hW.isIso_counit_app⟩⟩⟩
  obtain ⟨n, hn, h⟩ := hasPeriodicSections_toWeilSheaf K m q (e.inv.hom.app _ s)
  refine ⟨n, hn, ?_⟩
  have hs : e.hom.hom.app _ (e.inv.hom.app _ s) = s :=
    congr((($(e.inv_hom_id)).hom.app (op (q.extend F m))) s)
  rw [← hs]
  exact (congr($(e.hom.hom.naturality (extendFrobenius F m q n).op) _)).symm.trans
    (congrArg (e.hom.hom.app _) h)

end WebsterWilliamson.QuotientStack
