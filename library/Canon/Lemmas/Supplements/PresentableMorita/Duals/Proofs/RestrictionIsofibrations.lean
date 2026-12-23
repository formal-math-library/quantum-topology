import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.AlgebraEnds
import Canon.Lemmas.InfinityCat.SectionGluing

/-!
# Restriction of algebras to two parts of a shape

Let two monomorphisms of shapes end at the same shape.  Algebras of that shape are restricted to
both sources at once by an isofibration: to pairs of algebras if the images are disjoint, and
otherwise to pairs that agree over the intersection.

## Main results

* `Supplements.isPullback_overMap`: intersections of shapes;
* `Supplements.isIsofibration_of_isPullback_restrAlg`: restriction to parts that meet;
* `Supplements.isIsofibration_lift_restrAlg`: restriction to disjoint parts.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
  Limits
open CartesianMonoidalCategory (lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open Checks.MoritaMapping (overMap mono_overMap overMap_app_ne)

noncomputable section

namespace Supplements

/-- A chain of objects over the target of a monomorphism comes from the source if its maps factor
through the monomorphism. -/
theorem exists_nerveMap_overMap_eq {D : Type u} [Category.{v} D] {A B : D} (g : A ⟶ B) [Mono g]
    {d : SimplexCategoryᵒᵖ} (x : ComposableArrows (Over B)ᵒᵖ d.unop.len)
    (hx : ∀ k, ∃ l, l ≫ g = (x.obj k).unop.hom) :
    ∃ z : ComposableArrows (Over A)ᵒᵖ d.unop.len, (nerveMap (Over.map g).op).app d z = x := by
  choose l hl using hx
  let z : ComposableArrows (Over A)ᵒᵖ d.unop.len :=
    { obj := fun k => op (Over.mk (l k))
      map := fun {k k'} f => (Over.homMk (U := Over.mk (l k')) (V := Over.mk (l k))
        (x.map f).unop.left ((cancel_mono g).1 (by
          simp [hl]))).op
      map_id := fun k => by
        apply Quiver.Hom.unop_inj
        ext
        simp
      map_comp := fun {k k' k''} f f' => by
        apply Quiver.Hom.unop_inj
        ext
        simp }
  have e : ∀ {X Y : (Over B)ᵒᵖ} (u : X ⟶ Y) {a : X.unop.left ⟶ B} {b : Y.unop.left ⟶ B}
      (_ : a = X.unop.hom) (_ : b = Y.unop.hom) (w : u.unop.left ≫ a = b),
      HEq (Over.homMk (U := Over.mk b) (V := Over.mk a) u.unop.left w).op u := by
    rintro X Y u _ _ rfl rfl w
    rfl
  exact ⟨z, CategoryTheory.Functor.hext (fun k => congrArg (fun h => op (Over.mk h)) (hl k))
    fun k k' f => e (x.map f) (hl k) (hl k') (by simp [hl])⟩

/-- The nerve over the intersection of two shapes is the intersection of the nerves over them. -/
theorem isPullback_overMap {n : ℕ} {I₀ I₁ I₂ J : Fin n → SimplexCategory} {g₁ : I₀ ⟶ I₁}
    {g₂ : I₀ ⟶ I₂} {f₁ : I₁ ⟶ J} {f₂ : I₂ ⟶ J} (hf₁ : ∀ i, Mono (f₁ i)) (hf₂ : ∀ i, Mono (f₂ i))
    (sq : ∀ i, IsPullback (g₁ i) (g₂ i) (f₁ i) (f₂ i)) :
    IsPullback (overMap.{u} g₁) (overMap.{u} g₂) (overMap.{u} f₁) (overMap.{u} f₂) := by
  have w : overMap.{u} g₁ ≫ overMap.{u} f₁ = overMap.{u} g₂ ≫ overMap.{u} f₂ := by
    refine (Functor.map_comp _ _ _).symm.trans (Eq.trans (congrArg _ ?_) (Functor.map_comp _ _ _))
    exact funext fun i => (sq i).w
  have := mono_overMap.{u} f₁ hf₁
  have := mono_overMap.{u} f₂ hf₂
  have hg₁ : ∀ i, Mono (g₁ i) := fun i =>
    (MorphismProperty.monomorphisms _).of_isPullback (sq i).flip (hf₂ i)
  have := mono_overMap.{u} g₁ hg₁
  have : Mono ((DeltaN.lift.{u} n).map g₁) :=
    ⟨fun a b h => funext fun i => (cancel_mono (g₁ i)).1 (congrFun h i)⟩
  refine IsPullback.of_forall_isPullback_app fun d => (Types.isPullback_iff _ _ _ _).2
    ⟨congrArg (fun φ => φ.app d) w, fun x y h => (mono_iff_injective _).1 inferInstance h.1,
      fun x y h => ?_⟩
  obtain ⟨z, hz⟩ := exists_nerveMap_overMap_eq ((DeltaN.lift.{u} n).map g₁) (d := d) x fun k => by
    have h' := congrArg Opposite.unop (Functor.congr_obj h k)
    obtain ⟨X, hX⟩ : ∃ X, X = x.obj k := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = y.obj k := ⟨_, rfl⟩
    change (Over.map ((DeltaN.lift.{u} n).map f₁)).obj (x.obj k).unop =
      (Over.map ((DeltaN.lift.{u} n).map f₂)).obj (y.obj k).unop at h'
    rw [← hX, ← hY] at h'
    rw [← hX]
    clear hX hY h
    obtain ⟨⟨X, ⟨⟨⟩⟩, x⟩⟩ := X
    obtain ⟨⟨Y, ⟨⟨⟩⟩, y⟩⟩ := Y
    obtain rfl : X = Y := congrArg (fun t : Over (DeltaN.of.{u} J) => t.left) h'
    have e : x ≫ (DeltaN.lift.{u} n).map f₁ = y ≫ (DeltaN.lift.{u} n).map f₂ :=
      eq_of_heq (congr_arg_heq (fun t : Over (DeltaN.of.{u} J) => t.hom) h')
    exact ⟨fun i => (sq i).lift (x i) (y i) (congrFun e i), funext fun i => (sq i).lift_fst _ _ _⟩
  exact ⟨z, hz, (mono_iff_injective ((overMap.{u} f₂).app d)).1 inferInstance
    ((congrArg (fun φ => φ.app d z) w).symm.trans ((congrArg ((overMap.{u} f₁).app d) hz).trans h))⟩

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} [InnerFibration p]
  {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop} (h : PredStable p P)
  {I₀ I₁ I₂ J : Fin n → SimplexCategory}

include h in
omit [InnerFibration p] in
/-- Restriction keeps algebras with a stable property, for maps as vertices. -/
theorem pred_pre_overMap (f : I₁ ⟶ J) (s : ((ihom (NDelta.over.{u} J)).obj C) _⦋0⦌)
    (hs : P J ((homVertexEquiv _ C).symm s))
    (hm : (sections p (NDelta.overProj.{u} J)).obj (op ⦋0⦌) s) :
    P I₁ ((homVertexEquiv _ C).symm (((MonoidalClosed.pre (overMap.{u} f)).app C).app _ s)) := by
  refine (congrArg (P I₁) (homVertexEquiv_symm_pre_app (overMap.{u} f) s)).mpr (h f _ ?_ hs)
  rw [← homVertexEquiv_symm_ihom_map, (vertex_mem_fibre_iff _ _ _).1 hm, Equiv.symm_apply_apply]

/-- **Restriction of algebras to two parts of a shape that meet** is an isofibration to the pairs
that agree over the intersection. -/
theorem isIsofibration_of_isPullback_restrAlg
    (hP : ∀ M M' : NDelta.over.{u} J ⟶ C, AreNaturallyEquivalentOver p M M' → P J M → P J M')
    {g₁ : I₀ ⟶ I₁} {g₂ : I₀ ⟶ I₂} {f₁ : I₁ ⟶ J} {f₂ : I₂ ⟶ J} (hf₁ : ∀ i, Mono (f₁ i))
    (hf₂ : ∀ i, Mono (f₂ i)) (sq : ∀ i, IsPullback (g₁ i) (g₂ i) (f₁ i) (f₂ i)) {Y : SSet.{u}}
    {y₁ : Y ⟶ (predAlg p P I₁ : SSet.{u})} {y₂ : Y ⟶ (predAlg p P I₂ : SSet.{u})}
    (hY : IsPullback y₁ y₂ (restrAlg h g₁) (restrAlg h g₂)) {G : (predAlg p P J : SSet.{u}) ⟶ Y}
    (hG₁ : G ≫ y₁ = restrAlg h f₁) (hG₂ : G ≫ y₂ = restrAlg h f₂) :
    InfinityCat.IsIsofibration G := by
  have := mono_overMap.{u} f₁ hf₁
  have := mono_overMap.{u} f₂ hf₂
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have hι : ∀ {I I' : Fin n → SimplexCategory} (f : I ⟶ I'), restrAlg h f ≫ (predAlg p P I).ι =
      (predAlg p P I').ι ≫ (MonoidalClosed.pre (overMap.{u} f)).app C :=
    fun f => Subcomplex.lift_ι _ _
  have hY' : IsPullback y₁ y₂ ((predAlg p P I₁).ι ≫ (MonoidalClosed.pre (overMap.{u} g₁)).app C)
      ((predAlg p P I₂).ι ≫ (MonoidalClosed.pre (overMap.{u} g₂)).app C) := by
    rw [← hι, ← hι]
    exact IsPullback.mk' (by rw [reassoc_of% hY.w]) (fun T x y => hY.hom_ext) fun T x y e =>
      ⟨hY.lift x y ((cancel_mono (predAlg p P I₀).ι).1 (by simpa using e)), hY.lift_fst _ _ _,
        hY.lift_snd _ _ _⟩
  refine isIsofibration_of_isPullback_restrict (q := p) (v := NDelta.overProj.{u} J)
    (u₁ := NDelta.overProj.{u} I₁) (u₂ := NDelta.overProj.{u} I₂) (i := overMap.{u} f₁)
    (j := overMap.{u} f₂) (isPullback_overMap hf₁ hf₂ sq) rfl rfl (pred_pre_overMap h f₁)
    (pred_pre_overMap h f₂) (fun x y => hP _ _) hY' ?_ ?_
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hG₁)).trans (hι f₁)
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hG₂)).trans (hι f₂)

/-- **Restriction of algebras to two disjoint parts of a shape** is an isofibration to the pairs. -/
theorem isIsofibration_lift_restrAlg
    (hP : ∀ M M' : NDelta.over.{u} J ⟶ C, AreNaturallyEquivalentOver p M M' → P J M → P J M')
    {f₁ f₂ : I₁ ⟶ J} (hf₁ : ∀ i, Mono (f₁ i)) (hf₂ : ∀ i, Mono (f₂ i)) {i : Fin n}
    (hne : ∀ x y, f₁ i x ≠ f₂ i y) :
    InfinityCat.IsIsofibration (lift (restrAlg h f₁) (restrAlg h f₂)) := by
  have := mono_overMap.{u} f₁ hf₁
  have := mono_overMap.{u} f₂ hf₂
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have hQ : ∀ I : Fin n → SimplexCategory, Quasicategory (predAlg p P I : SSet.{u}) := fun I =>
    quasicategory_inf_fullSubcomplex _ _
  have := hQ J
  have := hQ I₁
  refine ⟨hQ J, quasicategory_tensorObj (predAlg p P I₁ : SSet.{u}) (predAlg p P I₁ : SSet.{u}),
    FieldTheoryResults.DefectTriple.innerFibration_restrictPair (q := p) (v := NDelta.overProj J)
      (overMap.{u} f₁) (overMap.{u} f₂) (overMap_app_ne hne) rfl rfl (pred_pre_overMap h f₁)
      (pred_pre_overMap h f₂), fun x y f ⟨hf⟩ => ?_⟩
  obtain ⟨x', e, he, hef⟩ := FieldTheoryResults.DefectTriple.exists_invertible_lift_restrictPair (q := p)
    (v := NDelta.overProj.{u} J) (u₁ := NDelta.overProj.{u} I₁) (u₂ := NDelta.overProj.{u} I₁)
    (overMap.{u} f₁) (overMap.{u} f₂) (overMap_app_ne hne) rfl rfl (pred_pre_overMap h f₁)
    (pred_pre_overMap h f₂) (fun M M' => hP _ _) x f (CoreKan.isInvertibleEdge_of_invStruct hf)
  exact ⟨x', e, IsInvertibleEdge.nonempty_invStruct (C := (predAlg p P J : SSet.{u})) he, hef⟩

end Supplements

end
