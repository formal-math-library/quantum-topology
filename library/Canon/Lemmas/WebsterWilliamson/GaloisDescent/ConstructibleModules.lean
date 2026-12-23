import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteSections
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.Constructible
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.ModuleSystems

/-!
# Galois descent for constructible sheaves

Let `k` be a finite field with algebraic closure `F`. The constructible Weil sheaves are the inverse
images of the constructible `ℓ`-adic sheaves over `k`, as they have finitely many sections.

## Main results

* `WebsterWilliamson.QuotientStack.hasPeriodicSections_of_isConstructible`
* `WebsterWilliamson.Adic.exists_extendModule_iso`: every constructible Weil sheaf is the inverse
  image of a constructible sheaf over `k`.
-/

open CategoryTheory Limits Opposite FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack LisseEtale Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

/-- A constructible Weil sheaf has periodic sections, as it has finitely many sections. -/
theorem QuotientStack.hasPeriodicSections_of_isConstructible {W : WeilSheaf S F R}
    (hW : Weil.IsConstructible ℓ (levelSystem W)) : HasPeriodicSections S F R W := fun m q s ↦ by
  have : Finite (W.obj.obj (op (q.extend F m))) :=
    finite_obj (K := levelSheaf W m) (p := (extendFunctor F).obj q) ((hW m).1 _)
  let φ (i : ℤ) : W.obj.obj (op (q.extend F m)) → W.obj.obj (op (q.extend F m)) :=
    W.obj.map (extendFrobenius F m q i).op
  have h₁ (i j : ℤ) (x) : φ (i + j) x = φ i (φ j x) := by
    dsimp only [φ]
    rw [extendFrobenius_add, op_comp, W.obj.map_comp, ModuleCat.comp_apply]
  have h₀ (x) : φ 0 x = x := by
    dsimp only [φ]
    rw [extendFrobenius_zero, op_id, W.obj.map_id, ModuleCat.id_apply]
  have h₂ : Function.LeftInverse (φ (-1)) (φ 1) := fun x ↦ (h₁ (-1) 1 x).symm.trans (h₀ x)
  have h₃ (n : ℕ) : φ n s = (φ 1)^[n] s := by
    induction n with
    | zero => exact h₀ s
    | succ n ih => rw [Function.iterate_succ_apply', ← ih, ← h₁, Nat.cast_succ, add_comm]
  obtain ⟨n, hn, h⟩ := h₂.injective.mem_periodicPts s
  exact ⟨n, hn, (h₃ n).trans h⟩

/-- The sections of a system over `k` that a number kills vanish in the member before if and only if
this holds for the inverse image. -/
theorem QuotientStack.forall_levelSystem_map_eq_zero_iff [S.IsAlgebraic]
    {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)} (m N : ℕ) :
    (∀ (p : (LisseEtale S F)ᵒᵖ) (x : (levelImage F K (m + 1)).obj.obj p), N • x = 0 →
      ((levelSystem ((toWeilSheaf S F R).obj K)).map (homOfLE m.le_succ).op).hom.app p x = 0) ↔
      ∀ (q : (LisseEtale S k)ᵒᵖ) (s : (K.obj (op (m + 1))).obj.obj q), N • s = 0 →
        (K.map (homOfLE m.le_succ).op).hom.app q s = 0 := by
  refine ⟨fun h q s hs ↦ ?_, fun h p x hx ↦ Weil.eq_zero_of_vanishesAt fun T ↦ ?_⟩
  · have h₁ := h _ (pullSection K (m + 1) (𝟙 ((extendFunctor F).obj q.unop)) s) (by
      rw [← map_nsmul, hs, map_zero])
    rw [← pullSection_app] at h₁
    exact (bijective_unitSection (F := F) m q.unop).1 (Subtype.ext
      ((congr($((levelImage F K m).obj.map_id _) _).symm.trans h₁).trans
        congr(Subtype.val $(map_zero (unitSection F K m q.unop))).symm))
  · obtain ⟨p', a, M, s, ha, hT, hs⟩ := exists_pullSection_eq x T
    have hs₀ : N • s = 0 := pullSection_toExtend_injective M (by
      rw [map_nsmul, hs, ← map_nsmul, hx, map_zero, map_zero])
    let π := (levelSystem ((toWeilSheaf S F R).obj K)).map (homOfLE m.le_succ).op
    have h₁ := pullSection_app M.toExtend m.le_succ s
    rw [h _ s hs₀, map_zero] at h₁
    exact ⟨p', a, ha, hT, congr($(π.hom.naturality a.op) x).symm.trans
      ((congrArg (π.hom.app _) hs.symm).trans h₁.symm)⟩

namespace Adic

variable [S.IsAlgebraic]

/-- Every constructible Weil sheaf is the inverse image of a constructible sheaf over `k`. -/
theorem exists_extendModule_iso [IsAlgClosed F] {V : WeilModule S F R ℓ}
    (hV : Weil.IsConstructible ℓ V.obj.obj.a) : ∃ K : BaseModule S R ℓ,
      Weil.IsConstructible ℓ K.obj ∧ Nonempty ((extendModule S F R ℓ).obj K ≅ V) := by
  let e := (toSystem S F R).asEquivalence
  let W := (toSystem S F R).inv.obj V.obj
  have hW : Weil.IsConstructible ℓ (levelSystem W) := ObjectProperty.prop_of_iso _
    ((forgetSystem S F R).mapIso (e.counitIso.app V.obj)).symm hV
  have h : IsIso ((toWeilSheafAdjunction S F R).counit.app W) :=
    (hasPeriodicSections_of_isConstructible hW).isIso_counit_app
  let j : (toWeilSheaf S F R).obj ((fixedSections S F R).obj W) ≅ W := @asIso _ _ _ _ _ h
  let i : ((extendModule S F R ℓ).obj ((fixedModule S F R ℓ).obj V)).obj ≅ V.obj :=
    (toSystem S F R).mapIso j ≪≫ e.counitIso.app V.obj
  refine ⟨(fixedModule S F R ℓ).obj V, (isConstructible_toWeilSheaf_iff (F := F)).1 ?_,
    ⟨ObjectProperty.isoMk _ i⟩⟩
  exact ObjectProperty.prop_of_iso _ ((forgetSystem S F R).mapIso i).symm hV

end Adic

end WebsterWilliamson
