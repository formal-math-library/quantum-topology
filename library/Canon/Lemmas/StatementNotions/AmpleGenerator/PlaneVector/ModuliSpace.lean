import Canon.Lemmas.StatementNotions.AmpleGenerator.FunctionBundle
import Canon.Lemmas.StatementNotions.AmpleGenerator.PlaneVector.LineBundle

/-!
# The moduli space of vectors in the plane

Let a vector in the plane with `n + 1` functions, read up to invertible matrices, be semistable if
the functions have no common zeros. Every vector is S-equivalent to zero, so projective `n`-space is
the moduli space. The line bundle `𝒪(1)` on it gives the line bundle on the stack on which the
matrices act by their inverse determinants.

## Main definitions

* `StatementNotions.PlaneVector.semistable k n`: the semistable families.
* `StatementNotions.PlaneVector.toProjective k n`: their map to projective space.
* `StatementNotions.PlaneVector.determinantBundle k n`: the line bundle on the stack.

## Main results

* `StatementNotions.PlaneVector.isModuliSpace_toProjective`: projective space is the moduli space.
* `StatementNotions.PlaneVector.nonempty_ofScheme_iso`: the line bundle comes from `𝒪(1)`.
* `StatementNotions.PlaneVector.exists_iso_tensorPow`: its powers are all line bundles.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry StackModule Matrix TopologicalSpace

noncomputable section

namespace StatementNotions

open Scheme.Modules hiding pullback

/-- Maps from a reduced scheme to any scheme that agree at all points are equal. -/
theorem hom_ext_of_fromSpecResidueField {S N : Scheme.{u}} [IsReduced S] {f g : S ⟶ N}
    (h : ∀ x, S.fromSpecResidueField x ≫ f = S.fromSpecResidueField x ≫ g) : f = g := by
  have hp (x : S) : f x = g x := by
    simpa using congr($(h x) default)
  refine Scheme.hom_ext_of_forall _ _ fun x => ?_
  obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := N) (x := f x) (U := ⊤) trivial
  have : IsAffine V := hV
  let W := f ⁻¹ᵁ V
  refine ⟨W, hx, ?_⟩
  have hf : Set.range (W.ι ≫ f) ⊆ Set.range V.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact p.2
  have hg : Set.range (W.ι ≫ g) ⊆ Set.range V.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hp p.1 ▸ p.2
  rw [← IsOpenImmersion.lift_fac V.ι _ hf, ← IsOpenImmersion.lift_fac V.ι _ hg]
  congr 1
  refine ext_of_fromSpecResidueField_eq _ _ (terminal.from _) Set.univ dense_univ (fun x _ => ?_)
    (terminal.hom_ext _ _)
  rw [← cancel_mono V.ι, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac,
      IsOpenImmersion.lift_fac, ← Category.assoc, ← Category.assoc,
    ← W.ι.SpecMap_residueFieldMap_fromSpecResidueField, Category.assoc, Category.assoc, h]

/-- On an integral scheme with one point every function is zero or invertible. -/
theorem eq_zero_or_isUnit {S : Scheme.{u}} [IsIntegral S] [Subsingleton S] (s : Γ(S, ⊤)) :
    s = 0 ∨ IsUnit s := by
  refine or_iff_not_imp_left.2 fun hs => ?_
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 (mt (basicOpen_eq_bot_iff s).1 hs)
  exact restrictFunction_top s ▸ isUnit_restrictFunction fun y _ => Subsingleton.elim x y ▸ hx

namespace PlaneVector

section SEquivalence

variable {k ι K : Type u} [Field k] [Field K] {P : ObjectProperty (ScaledFunction k ι)}
  {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}

/-- **An object over a field is S-equivalent to the one with the same functions in which the vector
is zero.** -/
theorem isSEquivalent_zeroPoint (hP : ∀ {a b : ScaledFunction k ι}, (a ⟶ b) → P b → P a)
    (x : CostructuredArrow ((P.inverseImage toScaled).ι ⋙ toBase) (Over.mk b)) [IsIso x.hom] :
    IsSEquivalent x (zeroPoint x) := by
  let e : x.left.obj.base.left ≅ Spec (CommRingCat.of K) := (Over.forget _).mapIso (asIso x.hom)
  have : Subsingleton x.left.obj.base.left := (Scheme.homeoOfIso e).toEquiv.subsingleton
  have : IsIntegral x.left.obj.base.left := isIntegral_of_isIso (x := x)
  by_cases h : ∃ i, IsUnit (x.left.obj.vec i)
  · obtain ⟨i, hi⟩ := h
    exact .rel _ _ (isDegeneration_zeroPoint hP (w := Pi.single i hi.unit⁻¹.val) (by simp))
  · have h0 (i : Fin 2) : x.left.obj.vec i = 0 :=
      (eq_zero_or_isUnit _).resolve_right fun hi => h ⟨i, hi⟩
    let g : withZero x.left.obj.toScaledFunction ⟶ x.left.obj := ⟨𝟙 _, 1, by simp, by simp [h0]⟩
    let f : zeroPoint x ⟶ x :=
      CostructuredArrow.homMk (ObjectProperty.homMk g) (Category.id_comp _)
    have hz : IsIso (zeroPoint x).hom := inferInstanceAs (IsIso x.hom)
    have := isStronglyCartesian_ι_comp (p := toBase) f.left
    exact .rel _ _ (isDegeneration_of_hom f)

end SEquivalence

section ModuliSpace

variable {k : Type} [Field k] {n : ℕ}

open ScaledFunction (withoutCommonZeros coordinateMap toProjectiveSpace)

/-- Functions without common zeros have none after an inverse image. -/
theorem withoutCommonZeros_of_hom {a b : ScaledFunction k (Fin (n + 1))} (f : a ⟶ b)
    (hb : withoutCommonZeros k n b) : withoutCommonZeros k n a := by
  obtain ⟨U, hU⟩ := ScaledFunction.exists_opens_withoutCommonZeros b
  have h : U = ⊤ := by simpa using (hU (𝟙 b)).1 hb
  exact (hU f).2 (h ▸ rfl)

variable (k n) in
/-- The families in which the functions have no common zeros. -/
abbrev semistable : ObjectProperty (PlaneVector k (Fin (n + 1))) :=
  (withoutCommonZeros k n).inverseImage toScaled

/-- The functions in a semistable family. -/
abbrev functions (a : (semistable k n).FullSubcategory) :
    (withoutCommonZeros k n).FullSubcategory :=
  ⟨a.obj.toScaledFunction, a.property⟩

/-- The semistable family in which the vector is zero. -/
abbrev semistableZero (a : (withoutCommonZeros k n).FullSubcategory) :
    (semistable k n).FullSubcategory :=
  ⟨withZero a.obj, a.property⟩

/-- The vector may be set to zero along maps of the families. -/
def semistableZeroMap {a b : (semistable k n).FullSubcategory} (f : a ⟶ b) :
    semistableZero (functions a) ⟶ semistableZero (functions b) :=
  ObjectProperty.homMk (withZeroMap (toScaled.map f.hom))

variable (s : Cocone ((semistable k n).ι ⋙ toBase)) (a : (semistable k n).FullSubcategory)

/-- A map of the semistable families to a scheme forgets the vector at points in fields. -/
theorem comp_app_semistableZero {K : Type} [Field K]
    {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)} (q : Over.mk b ⟶ a.obj.base) :
    q ≫ s.ι.app (semistableZero (functions a)) = q ≫ s.ι.app a := by
  let c : (semistable k n).FullSubcategory := ⟨a.obj.inverseImage q,
    withoutCommonZeros_of_hom (toScaled.map (a.obj.inverseImageMap q)) a.property⟩
  let f : c ⟶ a := ObjectProperty.homMk (a.obj.inverseImageMap q)
  let y : CostructuredArrow ((semistable k n).ι ⋙ toBase) (Over.mk b) :=
    CostructuredArrow.mk (Y := c) (𝟙 (Over.mk b))
  have hy : IsIso y.hom := inferInstanceAs (IsIso (𝟙 (Over.mk b)))
  have hz : IsIso (zeroPoint y).hom := hy
  have h := eq_of_isSEquivalent s (isSEquivalent_zeroPoint withoutCommonZeros_of_hom y)
  exact (s.w (semistableZeroMap f)).trans
    (((cancel_epi (CategoryTheory.inv (𝟙 (Over.mk b)))).1 h.symm).trans (s.w f).symm)

/-- A map of the semistable families to a scheme forgets the vector if the base is reduced. -/
theorem app_semistableZero_of_isReduced [IsReduced a.obj.base.left] :
    s.ι.app (semistableZero (functions a)) = s.ι.app a := by
  refine Over.OverMorphism.ext (hom_ext_of_fromSpecResidueField (S := a.obj.base.left) fun x => ?_)
  exact congrArg CommaMorphism.left
    (comp_app_semistableZero s a (K := a.obj.base.left.residueField x)
      (b := a.obj.base.left.fromSpecResidueField x ≫ a.obj.base.hom)
      (Over.homMk (a.obj.base.left.fromSpecResidueField x)))

/-- **A map of the semistable families to a scheme forgets the vector.** -/
theorem app_semistableZero : s.ι.app (semistableZero (functions a)) = s.ι.app a := by
  let u := universal k (Fin (n + 1))
  obtain ⟨f, -, -⟩ := existsUnique_toUniversal a.obj 1
  obtain ⟨U, hU⟩ : ∃ U : u.base.left.Opens, ∀ {a : PlaneVector k (Fin (n + 1))} (f : a ⟶ u),
      semistable k n a ↔ f.map.left ⁻¹ᵁ U = ⊤ :=
    (ScaledFunction.exists_opens_withoutCommonZeros u.toScaledFunction).imp fun _ h _ f =>
      h (toScaled.map f)
  let S : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ u.base.hom)
  let j : S ⟶ u.base := Over.homMk U.ι
  let c : (semistable k n).FullSubcategory := ⟨u.inverseImage j,
    (hU (u.inverseImageMap j)).2 U.ι_preimage_self⟩
  have hu : IsReduced u.base.left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (MvPolynomial (Fin (n + 1) ⊕ Fin 2) k))))
  have hc : IsReduced c.obj.base.left := isReduced_of_isOpenImmersion U.ι
  have hf : Set.range f.map.left ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [U.range_ι]
    exact ((hU f).1 a.property).ge (Opens.mem_top x)
  let l : a.obj.base ⟶ S := Over.homMk (IsOpenImmersion.lift U.ι f.map.left hf)
    ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w f.map))
  obtain ⟨g, hg, -⟩ := existsUnique_of_isStronglyCartesian (p := toBase) (u.inverseImageMap j) f l
    (Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι f.map.left hf))
  let g' : a ⟶ c := ObjectProperty.homMk g
  have h1 := s.w g'
  have h2 := s.w (semistableZeroMap g')
  have h3 := app_semistableZero_of_isReduced s c
  exact h2.symm.trans ((congrArg (_ ≫ ·) h3).trans h1)

omit s a

variable (k n) in
/-- The map of the semistable families to projective space that is given by the functions. -/
def toProjective : Cocone ((semistable k n).ι ⋙ toBase) where
  pt := Over.mk (projectiveSpaceToBase n k)
  ι :=
    { app := fun a => coordinateMap (functions a)
      naturality := fun a b f => (toProjectiveSpace k n).ι.naturality
        (ObjectProperty.homMk (toScaled.map f.hom) : functions a ⟶ functions b) }

/-- A map of the semistable families to a scheme, on those in which the vector is zero. -/
def restrictToZero (s : Cocone ((semistable k n).ι ⋙ toBase)) :
    Cocone ((withoutCommonZeros k n).ι ⋙ ScaledFunction.toBase) where
  pt := s.pt
  ι :=
    { app := fun a => s.ι.app (semistableZero a)
      naturality := fun a b f => s.ι.naturality
        (ObjectProperty.homMk (withZeroMap f.hom) : semistableZero a ⟶ semistableZero b) }

/-- **Projective space is the moduli space of the semistable families.** -/
theorem isModuliSpace_toProjective : IsModuliSpace (toProjective k n) where
  nonempty_isColimit := ⟨IsColimit.ofExistsUnique fun s => by
    let l := ScaledFunction.isColimitToProjectiveSpace (k := k) (n := n)
    refine ⟨l.desc (restrictToZero s), fun a => ?_, fun m hm => ?_⟩
    · exact (l.fac (restrictToZero s) (functions a)).trans (app_semistableZero s a)
    · exact l.uniq (restrictToZero s) m fun a => hm (semistableZero a)⟩
  exists_lift K _ _ b p := by
    obtain ⟨y, e, h⟩ := ScaledFunction.isModuliSpace_toProjectiveSpace.exists_lift K b p
    exact ⟨semistableZero y, e, h⟩
  eq_iff K _ _ b x y _ _ := by
    refine ⟨fun h => ?_, eq_of_isSEquivalent (toProjective k n)⟩
    let e : y.left.obj.base.left ≅ Spec (CommRingCat.of K) := (Over.forget _).mapIso (asIso y.hom)
    have : Nonempty y.left.obj.base.left := ⟨e.inv default⟩
    have : Subsingleton y.left.obj.base.left := (Scheme.homeoOfIso e).toEquiv.subsingleton
    obtain ⟨i, hi⟩ := ScaledFunction.exists_isUnit (functions y.left)
    have hg : y.hom ≫ CategoryTheory.inv x.hom ≫ (toProjective k n).ι.app x.left =
        (toProjective k n).ι.app y.left := by
      rw [h, IsIso.hom_inv_id_assoc]
    let r := y.hom ≫ CategoryTheory.inv x.hom
    have hr : r ≫ x.hom = y.hom := by simp [r]
    obtain ⟨f, hf⟩ := ScaledFunction.exists_hom (a := functions y.left) (b := functions x.left)
      r ((Category.assoc _ _ _).trans hg) hi
    let g : zeroPoint y ⟶ zeroPoint x := CostructuredArrow.homMk
      (ObjectProperty.homMk (withZeroMap f.hom)) ((congrArg (· ≫ x.hom) hf).trans hr)
    have hx : IsIso (zeroPoint x).hom := inferInstanceAs (IsIso x.hom)
    have hy : IsIso (zeroPoint y).hom := inferInstanceAs (IsIso y.hom)
    have := isStronglyCartesian_ι_comp (p := toBase) g.left
    exact .trans _ _ _ (isSEquivalent_zeroPoint withoutCommonZeros_of_hom x) (.trans _ _ _
      (.rel _ _ (isDegeneration_of_hom g))
      (.symm _ _ (isSEquivalent_zeroPoint withoutCommonZeros_of_hom y)))

end ModuliSpace

section DeterminantBundle

variable (k : Type) [Field k] (n : ℕ)

open ScaledFunction (functionBundle)

/-- The line bundle whose sections are the linear functions in the functions of the family. -/
def determinantBundle : StackModule (toBase (k := k) (ι := Fin (n + 1))) :=
  (functionBundle k n).pullback toScaled

theorem hasCocycle_determinantBundle :
    HasCocycle (determinantBundle k n) fun f => (f.mat.det⁻¹).val :=
  (ScaledFunction.hasCocycle_functionBundle k n).pullback toScaled

/-- The functions of the family are sections. -/
theorem sections_determinantBundle_ne_bot : ((determinantBundle k n).tensorPow 1).sections ≠ ⊥ := by
  refine ((hasCocycle_determinantBundle k n).tensorPow 1).sections_ne_bot (fun a => a.val 0)
    (fun {a b} f => ?_) (y := withZero (ScaledFunction.point 1))
    (one_ne_zero : (1 : Γ(Spec (CommRingCat.of k), ⊤)) ≠ 0)
  refine (congrArg₂ (· * ·) (f.pull_val 0) (pow_one (f.mat.det⁻¹).val)).trans ?_
  exact (mul_right_comm _ _ _).trans
    ((congrArg (· * a.val 0) f.mat.det.mul_inv).trans (one_mul _))

/-- **On the semistable families the bundle comes from `𝒪(1)` on projective space.** -/
theorem nonempty_ofScheme_iso : Nonempty (ofScheme (toProjective k n).ι.app
    (toProjective k n).w ((projectiveSpaceChartData n k).twist 1) ≅
      ((determinantBundle k n).tensorPow 1).pullback (semistable k n).ι) := by
  have h := hasCocycle_ofScheme_twist (toProjective k n).w
    (fun a => ScaledFunction.hasCoordinates_coordinateMap (functions a))
    (c := fun f => f.hom.mat.det) fun f => f.hom.pull_val
  exact h.nonempty_iso
    ((((hasCocycle_determinantBundle k n).tensorPow 1).congr fun _ => pow_one _).pullback _)

variable {k n} in
/-- **Every line bundle on the stack is a power of the bundle or inverse to one.** -/
theorem exists_iso_tensorPow {L : StackModule (toBase (k := k) (ι := Fin (n + 1)))}
    (hL : L.IsLineBundle) : ∃ m : ℕ, Nonempty (L ≅ (determinantBundle k n).tensorPow m) ∨ Nonempty
      (L.tensor ((determinantBundle k n).tensorPow m) ≅ (determinantBundle k n).tensorPow 0) := by
  have h := (hasCocycle_determinantBundle k n).tensorPow
  obtain ⟨i, hi⟩ := exists_hasCocycle hL
  obtain ⟨m, rfl | rfl⟩ := i.eq_nat_or_neg
  · refine ⟨m, Or.inr (((hi.tensor (h m)).congr fun f => ?_).nonempty_iso (h 0))⟩
    have h1 : f.mat.det ^ (m : ℤ) * f.mat.det⁻¹ ^ m = f.mat.det⁻¹ ^ 0 := by simp
    exact congrArg Units.val h1
  · refine ⟨m, Or.inl ((hi.congr fun f => ?_).nonempty_iso (h m))⟩
    have h1 : f.mat.det ^ (-m : ℤ) = f.mat.det⁻¹ ^ m := by simp
    exact congrArg Units.val h1

end DeterminantBundle

end PlaneVector

end StatementNotions
