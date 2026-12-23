import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.FaithfulCovers
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.JointRoots

/-!
# Points with a root at each image cover the points under them

Let morphisms of points of a prestack in groupoids be families of morphisms of their images in
finitely many others, and let double covers on parts of these be given.  The points with an element
at each image are then elements of as many double covers, for the involutions of the images.

## Main results

* `SatakeTheory.IsDoubleCover.comp`: inverse images of double covers.
* `SatakeTheory.isSignCover_jointSource`: the elements of all double covers.
* `SatakeTheory.coversLocus_fromSource`: they cover the points under them.
* `SatakeTheory.nonempty_iso_of_fromSource`: rational points with one image.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.OneLabel (exists_smooth_map)

noncomputable section

namespace SatakeTheory

section Several

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {S : ObjectProperty X.obj}
  (hS : ∀ {a b : X.obj} (m : a ⟶ b), (X.p.map m).hom.toRingHom.Smooth → S a → S b)
  {I : Type*} [Finite I] {R : I → ObjectProperty X.obj}
  (hR : ∀ i {a b : X.obj}, (a ⟶ b) → R i a → R i b)
  (h : ∀ i x, S x → ∀ p : PrimeSpectrum (X.p.obj x), ∃ (y : X.obj) (m : x ⟶ y), R i y ∧
    (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include hS hR h

/-- **Finitely many properties that points have smooth locally** are had together. -/
theorem exists_smooth_forall (x : X.obj) (hx : S x) (p : PrimeSpectrum (X.p.obj x)) :
    ∃ (y : X.obj) (m : x ⟶ y), (∀ i, R i y) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) := by
  have := Fintype.ofFinite I
  suffices H : ∀ s : Finset I, ∃ (y : X.obj) (m : x ⟶ y), (∀ i ∈ s, R i y) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) by
    obtain ⟨y, m, hy, hm⟩ := H Finset.univ
    exact ⟨y, m, fun i => hy i (Finset.mem_univ i), hm⟩
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : X.p.map (𝟙 x) = 𝟙 _ := X.p.map_id x
    exact ⟨x, 𝟙 x, fun i hi => (Finset.notMem_empty i hi).elim, e ▸ RingHom.Smooth.id _, p, by
      rw [e]
      rfl⟩
  | insert a s _ ih =>
    obtain ⟨y, m, hy, hm, q, rfl⟩ := ih
    obtain ⟨z, n, hz, hn, r, rfl⟩ := h a y (hS m hm hx) q
    refine ⟨z, m ≫ n, fun i hi => ?_, ?_, r, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [hz, hR i n (hy i hi)]
    · rw [X.p.map_comp]
      exact hm.comp hn
    · rw [X.p.map_comp]
      rfl

end Several

section Cover

variable {k : Type u} [CommRing k] {O W : ClassicalPrestack k} {β : W.baseCenter}
  {F : W.obj ⥤ Type u}

/-- **Inverse images of double covers are double covers.** -/
theorem IsDoubleCover.comp (hF : IsDoubleCover β F) (q : O.toBasedCategory ⥤ᵇ W.toBasedCategory)
    {γ : O.baseCenter} (h : ∀ a, q.map (γ.1.app a) = β.1.app (q.obj a)) :
    IsDoubleCover γ (q.toFunctor ⋙ F) := by
  obtain ⟨⟨C, _, p⟩, hl, hc⟩ := O
  obtain ⟨G, hG⟩ := q
  change C ⥤ W.obj at G
  change G ⋙ W.p = p at hG
  subst hG
  refine ⟨fun y s hy => ?_, fun y s t hy => ?_, fun y p hy => ?_⟩
  · exact (congrArg (fun f => F.map f s ≠ s) (h y)).mpr (hF.map_ne (G.obj y) s hy)
  · obtain ⟨e, he, h'⟩ := hF.exists_idempotent (G.obj y) s t hy
    refine ⟨e, he, fun {z} φ => ⟨(h' (G.map φ)).1, fun h₀ => ((h' (G.map φ)).2 h₀).trans ?_⟩⟩
    exact congrArg (fun f => F.map f s) ((congrArg (G.map φ ≫ ·) (h z).symm).trans
      (G.map_comp _ _).symm)
  · obtain ⟨z, m, ⟨s⟩, hm, q, rfl⟩ := hF.exists_smooth (G.obj y) p hy
    obtain ⟨y', μ, e, hμ, hsm, hs⟩ :=
      exists_smooth_map (X := ⟨⟨C, inferInstance, G ⋙ W.p⟩, hl, hc⟩) y (W.p.map m) hm q
    obtain ⟨θ, -, -⟩ := W.existsUnique_factor m (G.map μ) (eqToHom e) hμ.symm
    exact ⟨y', μ, ⟨F.map θ s⟩, hsm, hs⟩

/-- Over a field the involution exchanges the elements of a double cover. -/
theorem IsDoubleCover.exists_map_eq (hF : IsDoubleCover β F) {y : W.obj}
    (hy : IsField (W.p.obj y)) (s t : F.obj y) : ∃ γ : W.baseCenter, F.map (γ.1.app y) s = t := by
  let _ := hy.toField
  obtain ⟨e, he, h⟩ := hF.exists_idempotent y s t inferInstance
  have hid : (W.p.map (𝟙 y)).hom e = e := by
    rw [W.p.map_id]
    rfl
  have h := h (𝟙 y)
  rw [hid, Functor.map_id_apply, Functor.map_id_apply, Category.id_comp] at h
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 he with he | he
  · exact ⟨β, (h.2 he).symm⟩
  · exact ⟨1, (Functor.map_id_apply F y s).trans (h.1 he).symm⟩

end Cover

section Source

variable {k : Type u} [Field k] {ι : Type} {Q : ClassicalPrestack k} {P : ι → ClassicalPrestack k}
  {T : ∀ i, Q.toBasedCategory ⥤ᵇ (P i).toBasedCategory} (hT : IsJoint T)
  {L : ∀ i, ObjectProperty (P i).obj} {hL : ∀ i {a b : (P i).obj}, (a ⟶ b) → L i a → L i b}
  {β : ∀ i, (restrictPoints (P i) (L i) (hL i)).baseCenter} (hβ : ∀ i, β i * β i = 1)
  {R : ∀ i, (restrictPoints (P i) (L i) (hL i)).obj ⥤ Type u} (hR : ∀ i, IsDoubleCover (β i) (R i))

include hβ hR

/-- **Families of elements at the images are elements of several double covers.** -/
theorem isSignCover_jointSource [DecidableEq ι] :
    IsSignCover (fun i => jointCentre (hT.restrict hL) (Pi.mulSingle i (β i)))
      (fun i => (toPart T hL i).toFunctor ⋙ R i) (elementsProj _ (jointRoots T R))
      (fun i c => c.2 i) where
  mul_self i := by rw [← map_mul, ← Pi.mulSingle_mul, hβ, Pi.mulSingle_one, map_one]
  isDoubleCover i := (hR i).comp _ fun a => (map_jointCentre (hT.restrict hL) _ a i).trans
    (by rw [Pi.mulSingle_eq_same])
  map_eq {i j} h y t := by
    have e : (toPart T hL j).map ((jointCentre (hT.restrict hL) (Pi.mulSingle i (β i))).1.app y) =
        𝟙 _ := (map_jointCentre (hT.restrict hL) _ y j).trans (by
      rw [Pi.mulSingle_eq_of_ne h.symm]
      rfl)
    exact (congrArg (fun f => (R j).map f t) e).trans (Functor.map_id_apply (R j) _ t)
  map_section ψ i := congrFun ψ.2 i
  existsUnique_map φ h := ⟨CategoryOfElements.homMk _ _ φ (funext h), rfl, fun _ h' =>
    CategoryOfElements.ext _ _ _ h'⟩
  exists_map y t := ⟨⟨y, t⟩, 𝟙 y, fun i => Functor.map_id_apply (_ ⋙ R i) y (t i)⟩

include hT in
/-- **The points with elements cover those whose images lie in the parts.** -/
theorem coversLocus_fromSource [Finite ι] :
    CoversLocus (fromSource T R) {a | jointProperty T L a} where
  mem b _ := b.1.property
  exists_smooth a ha hred p := by
    classical
    obtain ⟨y, m, hy, hm⟩ := exists_smooth_forall (X := jointPart T hL)
      (S := fun y => IsReduced (Q.p.obj y.obj)) (fun {a b} m hm ha => by
        have : IsReduced ((jointPart T hL).p.obj a) := ha
        algebraize [((jointPart T hL).p.map m).hom.toRingHom]
        exact (isReduced_of_smooth ((jointPart T hL).p.obj a) ((jointPart T hL).p.obj b) :))
      (R := fun i y => Nonempty ((R i).obj ((toPart T hL i).obj y)))
      (fun i _ _ f => Nonempty.map ((R i).map ((toPart T hL i).map f)))
      (fun i y hy q => ((isSignCover_jointSource hT hβ hR).isDoubleCover i).exists_smooth y q hy)
      ⟨a, ha⟩ hred p
    exact ⟨⟨y, fun i => (hy i).some⟩, m.hom, hm⟩

omit hβ in
include hT in
/-- **Rational points with elements are isomorphic if the points under them are.** -/
theorem nonempty_iso_of_fromSource {b b' : (jointSource T R).obj}
    (hb : Nonempty ((jointSource T R).p.obj b ≅ CommAlgCat.of k k))
    (h : Nonempty ((fromSource T R).obj b ≅ (fromSource T R).obj b')) : Nonempty (b ≅ b') := by
  have hb' : IsField (Q.p.obj b'.1.obj) := isField_of_obj_iso (Φ := fromSource T R) hb h
  obtain ⟨i⟩ := h
  let i' : b.1 ≅ b'.1 := (jointProperty T L).fullyFaithfulι.preimageIso i
  have key (j : ι) : ∃ γ : (restrictPoints (P j) (L j) (hL j)).baseCenter,
      (R j).map (γ.1.app _) ((R j).map ((toPart T hL j).map i'.hom) (b.2 j)) = b'.2 j :=
    (hR j).exists_map_eq (y := (toPart T hL j).obj b'.1)
      (show IsField ((P j).p.obj ((T j).obj b'.1.obj)) from ((T j).w_obj b'.1.obj).symm ▸ hb') _ _
  choose γ hγ using key
  let m : b ⟶ b' := CategoryOfElements.homMk _ _
    (i'.hom ≫ (jointCentre (hT.restrict hL) γ).1.app b'.1) (funext fun j => by
      refine Eq.trans (congrArg (fun f => (R j).map f (b.2 j)) ?_)
        ((Functor.map_comp_apply ..).trans (hγ j))
      exact ((toPart T hL j).map_comp _ _).trans
        (congrArg _ (map_jointCentre (hT.restrict hL) γ _ j)))
  have h₁ : (jointPart T hL).p.map m.1 = (jointPart T hL).p.map i'.hom :=
    ((jointPart T hL).p.map_comp _ _).trans ((congrArg (_ ≫ ·)
      ((jointCentre (hT.restrict hL) γ).2 b'.1)).trans (Category.comp_id _))
  have : IsIso ((jointSource T R).p.map m) := by
    change IsIso ((jointPart T hL).p.map m.1)
    rw [h₁]
    infer_instance
  have := (jointSource T R).isStronglyCocartesian m
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (jointSource T R).p
    ((jointSource T R).p.map m) m
  exact ⟨asIso m⟩

end Source

end SatakeTheory

end
