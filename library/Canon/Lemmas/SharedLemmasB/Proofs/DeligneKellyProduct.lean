import Canon.Bridge.Proofs.Export.Category.CopowerSemisimple
import Canon.Lemmas.FurtherNotions.DeligneKellyGroupoid

/-!
# Deligne–Kelly products of presentable linear categories: the two definitions agree

`PrTensor.IsDeligneKellyProduct` asks a functor of two variables to be universal for categories of
functors with all natural transformations, over a field, and `Canon.IsDeligneKellyProduct` for the
groupoids with the natural isomorphisms only, over a ring and for categories of any size.  In the
setting of the first definition the two agree: `SharedLemmasB.isDeligneKellyProduct_iff_other`.  So
over a perfect field the products of ind-completions of finite semisimple categories are such
categories again in the first sense too: `SharedLemmasB.exists_isIndFiniteSemisimple`.
-/

open CategoryTheory Limits

namespace SharedLemmasB

universe u v v' w w'

/-- Whether a functor restricts to an equivalence of groupoids between two full subcategories
depends on the objects of these only. -/
theorem isEquivalence_core_lift_congr {A : Type w} [Category.{v} A] {B : Type w'} [Category.{v'} B]
    (F : A ⥤ B) {p p' : ObjectProperty A} {q q' : ObjectProperty B} (hp : p = p') (hq : q = q')
    (h : ∀ X : p.FullSubcategory, q (F.obj X.obj))
    (h' : ∀ X : p'.FullSubcategory, q' (F.obj X.obj)) :
    (q.lift (p.ι ⋙ F) h).core.IsEquivalence ↔ (q'.lift (p'.ι ⋙ F) h').core.IsEquivalence := by
  subst hp hq
  rfl

variable {k : Type u} [Field k]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- The two notions of a cocontinuous linear functor agree. -/
theorem isCocontinuousLinear_iff_other (F : M ⥤ N) :
    PrTensor.IsCocontinuousLinear k F ↔ Canon.IsCocontinuousLinear k F :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.additive, h.linear, h.preservesColimits⟩⟩

/-- The two notions of a functor that is cocontinuous and linear in each variable agree. -/
theorem isCocontinuousBilinear_iff_other (T : M ⥤ N ⥤ P) :
    PrTensor.IsCocontinuousBilinear k T ↔ Canon.IsCocontinuousBilinear k T :=
  ⟨fun h => ⟨fun m => (isCocontinuousLinear_iff_other _).1 (h.1 m),
    fun n => (isCocontinuousLinear_iff_other _).1 (h.2 n)⟩,
  fun h => ⟨fun m => (isCocontinuousLinear_iff_other _).2 (h.cocontinuousLinear_left m),
    fun n => (isCocontinuousLinear_iff_other _).2 (h.cocontinuousLinear_right n)⟩⟩

/-- **The two Deligne–Kelly products agree**: for categories over a field in the universes of the
official definition, a functor of two variables is a product in one sense exactly when it is one in
the other. -/
theorem isDeligneKellyProduct_iff_other (T : M ⥤ N ⥤ P) :
    PrTensor.IsDeligneKellyProduct k T ↔ Canon.IsDeligneKellyProduct k T := by
  rw [FurtherNotions.DeligneKelly.isDeligneKellyProduct_iff_core]
  have key (hT : PrTensor.IsCocontinuousBilinear k T) (hT' : Canon.IsCocontinuousBilinear k T)
      (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] :
      (PrTensor.postcompBilinear k L T hT).core.IsEquivalence ↔
        (hT'.postcomp k L).core.IsEquivalence :=
    isEquivalence_core_lift_congr
      (Functor.whiskeringRight N P L ⋙ (Functor.whiskeringLeft M (N ⥤ P) (N ⥤ L)).obj T)
      (funext fun G => propext (isCocontinuousLinear_iff_other G))
      (funext fun G => propext (isCocontinuousBilinear_iff_other G)) _ _
  exact ⟨fun ⟨hP, hT, h⟩ => ⟨hP, (isCocontinuousBilinear_iff_other T).1 hT,
      fun L _ _ _ _ => (key hT _ L).1 (h L)⟩,
    fun h => ⟨h.isLocallyPresentable, (isCocontinuousBilinear_iff_other T).2
      h.isCocontinuousBilinear, fun L _ _ _ _ => (key _ h.isCocontinuousBilinear L).2
        (h.isEquivalence L)⟩⟩

/-- Over a perfect field a Deligne–Kelly product, in the first sense, of ind-completions of finite
semisimple categories is abelian and is again one. -/
theorem exists_isIndFiniteSemisimple [PerfectField k]
    {M : Type (u + 1)} [Category.{u} M] [Abelian M] [Linear k M] [Canon.IsIndFiniteSemisimple k M]
    {N : Type (u + 1)} [Category.{u} N] [Abelian N] [Linear k N] [Canon.IsIndFiniteSemisimple k N]
    {T : M ⥤ N ⥤ P} (h : PrTensor.IsDeligneKellyProduct k T) :
    ∃ a : Canon.IsAbelianCategory P, letI := a.abelian; Canon.IsIndFiniteSemisimple k P :=
  have := Canon.IsIndFiniteSemisimple.hasCoproducts (k := k) (M := N)
  Export.CopowerSemisimple.exists_isIndFiniteSemisimple ((isDeligneKellyProduct_iff_other T).1 h)

end SharedLemmasB
