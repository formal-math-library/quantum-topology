import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.DerivedTest

/-!
# Cup products respect relations between paired classes

Let an exact functor `F` have a right adjoint on derived categories and let a family `ψ` of classes
`F M ⟶ K` pair classes `z` out of `O` to classes `F O ⟶ K`. If cup products are given by cup pairs,
lifts to the value `Y` of the adjoint at `K` are unique and shifted maps to `Y` are detected by
their composites, then a relation by a class of `K` between paired classes holds between the
paired cup products.

## Main results

* `SatakeTheory.gradedComp_eq_of_cupPairs`
-/

noncomputable section

universe w w' t t' v v' u u'

open CategoryTheory Limits DerivedCategory CategoryTheory.Abelian Finset LanglandsSatake

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]
  {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasExt.{w'} C'] [HasDerivedCategory.{t'} C']
  (F : C ⥤ C') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {R : DerivedCategory C' ⥤ DerivedCategory C} (adj : F.mapDerivedCategory ⊣ R)
  {O M : C} {K : C'} (ψ : ∀ i, Ext.{w'} (F.obj M) K i) (τ : Ext.{w'} K K 2)
  {A' : DerivedCategory C} {p : (singleFunctor C 0).obj O ⟶ A'} {s t : ℤ}
  {χ : ShiftedHom A' ((singleFunctor C 0).obj O) s →+
    ShiftedHom ((singleFunctor C 0).obj O) ((singleFunctor C 0).obj O) t} {a : ℕ}

include adj in
/-- **Cup products respect relations by a class of the target between paired classes.** -/
theorem gradedComp_eq_of_cupPairs (hst : s + (a : ℤ) = t)
    (huniq : ∀ (n : ℤ) (g : ShiftedHom A' (R.obj ((singleFunctor C' 0).obj K)) n),
      p ≫ g = 0 → g = 0)
    (hdet : ∀ (n : ℤ)
      (y : ShiftedHom ((singleFunctor C 0).obj O) (R.obj ((singleFunctor C' 0).obj K)) n),
      (∀ (l : ℤ) (w : ShiftedHom (R.obj ((singleFunctor C' 0).obj K))
        ((singleFunctor C 0).obj O) l) (e : l + n = t), y.comp w e = 0) → y = 0)
    (z Tz z' Tz' : ∀ q, Ext.{w} O M q)
    (hz : ∀ q, IsCupPair p χ a (z q).hom (Tz (q + a)).hom)
    (hz' : ∀ q, IsCupPair p χ a (z' q).hom (Tz' (q + a)).hom)
    (hlow : ∀ q, q < a → Tz q = 0) (hlow' : ∀ q, q < a → Tz' q = 0)
    (he : gradedComp (gradedComp (gradedMap F z) ψ) (gradedSingle τ) =
      gradedComp (gradedMap F z') ψ) :
    gradedComp (gradedComp (gradedMap F Tz) ψ) (gradedSingle τ) =
      gradedComp (gradedMap F Tz') ψ := by
  let B := (singleFunctor C 0).obj O
  let Y := R.obj ((singleFunctor C' 0).obj K)
  let G := F.mapDerivedCategory
  let ι := F.mapDerivedCategorySingleFunctor 0
  let ε : G.obj Y ⟶ (singleFunctor C' 0).obj K := adj.counit.app _
  -- shifted maps into `Y` as shifted maps out of the images
  let Φ : ∀ (W : DerivedCategory C) (i : ℤ),
      ShiftedHom W Y i →+ ShiftedHom (G.obj W) ((singleFunctor C' 0).obj K) i := fun W i =>
    AddMonoidHom.mk' (fun v => (v.map G).comp (.mk₀ 0 rfl ε) (zero_add i)) fun v v' => by simp
  have hΦ : ∀ W i, Function.Bijective (Φ W i) := fun W i => bijective_map_comp_counit adj W _ i
  choose Ψ hΨ using fun i : ℕ => (hΦ ((singleFunctor C 0).obj M) i).2 (ι.hom.app M ≫ (ψ i).hom)
  obtain ⟨θ, hθ⟩ := (hΦ Y 2).2 (ε ≫ τ.hom)
  -- paired classes in one degree, downstairs
  let U : (∀ q, Ext.{w} O M q) → ∀ m : ℕ, ShiftedHom B Y (m : ℤ) := fun x m =>
    ∑ q ∈ (antidiagonal m).attach, (x q.1.1).hom.comp (Ψ q.1.2)
      (by have := mem_antidiagonal.1 q.2; omega)
  have hU : ∀ x (m : ℕ), Φ B m (U x m) =
      ι.hom.app O ≫ (gradedComp (gradedMap F x) ψ m).hom := by
    intro x m
    rw [gradedComp, map_sum, ← Ext.homAddEquiv_apply, map_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hm : (q.1.2 : ℤ) + q.1.1 = m := by have := mem_antidiagonal.1 q.2; omega
    rw [Ext.homAddEquiv_apply, Ext.comp_hom, gradedMap, Ext.mapExactFunctor_hom]
    change (ShiftedHom.map ((x q.1.1).hom.comp (Ψ q.1.2) hm) G).comp (.mk₀ 0 rfl ε) _ = _
    rw [ShiftedHom.map_comp, ShiftedHom.comp_assoc (a₂₃ := (q.1.2 : ℤ)) _ _ _ hm (zero_add _)
      (by omega)]
    have e : ((Ψ q.1.2).map G).comp (.mk₀ 0 rfl ε) (zero_add _) =
        ι.hom.app M ≫ (ψ q.1.2).hom := hΨ q.1.2
    rw [e]
    simp [ShiftedHom.comp, ι, G]
  have hcomp : ∀ {m l : ℤ} (v : ShiftedHom B Y m) (h : (2 : ℤ) + m = l),
      Φ B l (v.comp θ h) = (Φ B m v).comp τ.hom (by simpa using h) := by
    intro m l v h
    change (ShiftedHom.map (v.comp θ h) G).comp (.mk₀ 0 rfl ε) _ =
      ((v.map G).comp (.mk₀ 0 rfl ε) _).comp τ.hom _
    rw [ShiftedHom.map_comp, ShiftedHom.comp_assoc (a₂₃ := (2 : ℤ)) _ _ _ h (zero_add _) (by omega),
      ShiftedHom.comp_assoc (a₂₃ := (2 : ℤ)) _ _ _ (zero_add m) (by simp) (by simp; omega),
      ShiftedHom.mk₀_comp]
    exact congrArg (fun y => (v.map G).comp y h) hθ
  have hpair : ∀ x Tx : ∀ q, Ext.{w} O M q,
      (∀ q, IsCupPair p χ a (x q).hom (Tx (q + a)).hom) → (∀ q, q < a → Tx q = 0) → ∀ m,
      IsCupPair p χ a (U x m) (U Tx (m + a)) := by
    intro x Tx hx hxlow m
    have hsum : U Tx (m + a) = ∑ q ∈ (antidiagonal m).attach, (Tx (q.1.1 + a)).hom.comp (Ψ q.1.2)
        (by have := mem_antidiagonal.1 q.2; omega) := by
      refine (Finset.sum_of_injOn (fun q => ⟨(q.1.1 + a, q.1.2), by
        have := mem_antidiagonal.1 q.2; rw [mem_antidiagonal]; omega⟩) ?_ ?_ ?_ ?_).symm
      · rintro ⟨⟨i, j⟩, hi⟩ _ ⟨⟨i', j'⟩, hi'⟩ _ h
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at h ⊢
        omega
      · exact fun q _ => mem_attach _ _
      · rintro ⟨⟨i, j⟩, hi⟩ _ h
        have hia : i < a := by
          by_contra hia
          refine h ⟨⟨(i - a, j), ?_⟩, mem_attach _ _, ?_⟩
          · rw [mem_antidiagonal] at hi ⊢; omega
          · exact Subtype.ext (Prod.ext (by change i - a + a = i; omega) rfl)
        rw [hxlow i hia, Ext.zero_hom, ShiftedHom.zero_comp]
      · exact fun q _ => rfl
    rw [hsum]
    exact IsCupPair.sum (by push_cast; rfl) _ _ _ fun q _ =>
      (hx q.1.1).comp (Ψ q.1.2) _ (by have := mem_antidiagonal.1 q.2; push_cast; omega)
  -- the relation downstairs
  have hlowU : ∀ q, q < a → gradedComp (gradedMap F Tz) ψ q = 0 ∧
      gradedComp (gradedMap F Tz') ψ q = 0 := fun q hq => by
    constructor <;> rw [gradedComp] <;> refine Finset.sum_eq_zero fun i _ => ?_
    · rw [gradedMap, hlow _ (by have := mem_antidiagonal.1 i.2; omega), Ext.mapExactFunctor_zero,
        Ext.zero_comp]
    · rw [gradedMap, hlow' _ (by have := mem_antidiagonal.1 i.2; omega), Ext.mapExactFunctor_zero,
        Ext.zero_comp]
  funext q
  by_cases hqa : q < a
  · rw [(hlowU q hqa).2]
    rcases Nat.lt_or_ge q 2 with hq | hq
    · exact gradedComp_gradedSingle_eq_zero _ _ hq
    · obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
      rw [gradedComp_gradedSingle, (hlowU r (by omega)).1, Ext.zero_comp]
  obtain ⟨m, rfl⟩ : ∃ m, q = m + a := ⟨q - a, by omega⟩
  -- the relation in degree `m` gives one between the maps into `Y`
  have key : ∀ x x' : ∀ q, Ext.{w} O M q, ∀ (l : ℕ) (h : (2 : ℤ) + l = (l + 2 : ℕ)),
      U x' (l + 2) = (U x l).comp θ h ↔
      gradedComp (gradedMap F x') ψ (l + 2) = (gradedComp (gradedMap F x) ψ l).comp τ rfl := by
    intro x x' l h
    rw [← (hΦ B _).1.eq_iff, hcomp, hU, hU, Ext.ext_iff, Ext.comp_hom]
    refine Iff.trans ?_ (cancel_epi (ι.hom.app O))
    simp [ShiftedHom.comp]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · -- nothing below the degree of the class: the image is zero
    have h0 : U z' m = 0 := (hΦ B m).1 <| by
      rw [hU, ← congrFun he m, gradedComp_gradedSingle_eq_zero _ _ hm, Ext.zero_hom, comp_zero,
        map_zero]
    have hv : IsCupPair p χ a (0 : ShiftedHom B Y ((m : ℤ) - 2))
        (0 : ShiftedHom B Y ((m : ℤ) - 2 + a)) := IsCupPair.zero rfl
    have hT : U Tz' (m + a) = 0 :=
      (hv.of_eq_comp (hpair z' Tz' hz' hlow' m) (huniq _) (hdet _) hst θ (n := (m : ℤ))
        (n' := ((m + a : ℕ) : ℤ)) (by omega) (by push_cast; omega)
        (h0.trans (ShiftedHom.zero_comp _ _ _ _).symm)).trans (ShiftedHom.zero_comp _ _ _ _)
    have hT' : gradedComp (gradedMap F Tz') ψ (m + a) = 0 := by
      apply Ext.ext
      rw [← cancel_epi (ι.hom.app O), ← hU, hT, map_zero, Ext.zero_hom, comp_zero]
    rw [hT']
    rcases Nat.lt_or_ge (m + a) 2 with hq | hq
    · exact gradedComp_gradedSingle_eq_zero _ _ hq
    · obtain ⟨r, hr⟩ : ∃ r, m + a = r + 2 := ⟨m + a - 2, by omega⟩
      rw [hr, gradedComp_gradedSingle, (hlowU r (by omega)).1, Ext.zero_comp]
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
  have h1 : U z' (l + 2) = (U z l).comp θ (by omega) :=
    (key z z' l _).2 (by rw [← congrFun he (l + 2), gradedComp_gradedSingle])
  have h2 := (hpair z Tz hz hlow l).of_eq_comp (hpair z' Tz' hz' hlow' (l + 2)) (huniq _) (hdet _)
    hst θ (by omega) (by push_cast; omega) h1
  have hl : l + 2 + a = l + a + 2 := by omega
  rw [hl, gradedComp_gradedSingle]
  refine ((key Tz Tz' (l + a) (by omega)).1 ?_).symm
  convert h2 using 2 <;> omega

end SatakeTheory

end
