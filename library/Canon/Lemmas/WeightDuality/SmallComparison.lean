import Canon.Lemmas.EtaleDuality.AffineComparison
import Canon.Lemmas.WeightDuality.SmallRestriction

/-!
# Inverse images of sheaves on a quotient stack on small étale sites

Let `f : p ⟶ q` be a morphism of affine schemes over a quotient stack. A sheaf `K` on the
lisse-étale site restricts to the small étale sites of both schemes. There is a map from the
restriction to `q` to the direct image of the restriction to `p`. Its adjoint is an isomorphism, if
`K` is compatible with the inverse image along `f`. Conversely, if it is an isomorphism, then the
sections of `K` on `p` and `q` are compatible with the inverse image along `f`.

## Main definitions

* `WeightDuality.schemeMap f`: the morphism of schemes.
* `WeightDuality.smallPushHom f K`: the map to the direct image.

## Main results

* `WeightDuality.isIso_smallPushHom`
* `WeightDuality.isInverseImageOnSections_of_isIso`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry WebsterWilliamson QuotientStack EtaleDuality
open EtaleDuality.AffineEtale (ring ringMap)

noncomputable section

attribute [local instance] QuotientStack.smallAlgebra QuotientStack.smallBaseAlgebra

namespace WeightDuality

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p q : LisseEtale S F} (f : p ⟶ q)

/-- The morphism of schemes of a morphism of the lisse-étale site. -/
abbrev schemeMap : p.spectrum ⟶ q.spectrum :=
  Spec.map (CommRingCat.ofHom f.algHom.toRingHom)

/-- The base change of affine étale schemes along a morphism of the lisse-étale site. -/
abbrev smallBaseChange : q.spectrum.AffineEtale ⥤ p.spectrum.AffineEtale :=
  letI := f.algHom.toRingHom.toAlgebra
  affineBaseChange q.ring p.ring

/-- The morphism of schemes of a composite. -/
theorem schemeMap_comp {r : LisseEtale S F} (g : q ⟶ r) :
    schemeMap (f ≫ g) = schemeMap f ≫ schemeMap g :=
  Spec.map_comp (CommRingCat.ofHom g.algHom.toRingHom) (CommRingCat.ofHom f.algHom.toRingHom)

/-- Morphisms over `f` of affine étale schemes are given by morphisms of schemes. -/
theorem exists_schemeMap_eq {c : p.spectrum.AffineEtale} {d : q.spectrum.AffineEtale}
    {φ : Spec (ring c) ⟶ Spec (ring d)} (h : φ ≫ d.hom = c.hom ≫ schemeMap f) :
    ∃ g : (smallToLisse p).obj c ⟶ (smallToLisse q).obj d, schemeMap g = φ ∧
      g ≫ ((ofSmall q).obj d).hom = ((ofSmall p).obj c).hom ≫ f := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective φ
  rw [← QuotientStack.specMap_algebraMap d, ← QuotientStack.specMap_algebraMap c,
    ← Spec.map_comp, ← Spec.map_comp] at h
  obtain ⟨g, hg⟩ := exists_functionMap_eq (U := d) (Y := Over.mk (((ofSmall p).obj c).hom ≫ f))
    (f := φ.hom) fun a ↦ congr(($(Spec.map_injective h)).hom a)
  exact ⟨g.left, congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) hg, Over.w g⟩

variable {f} in
/-- Morphisms over `f` of affine étale schemes are determined by the morphisms of schemes. -/
theorem hom_ext_of_schemeMap {c : p.spectrum.AffineEtale} {d : q.spectrum.AffineEtale}
    {g h : (smallToLisse p).obj c ⟶ (smallToLisse q).obj d} (e : schemeMap g = schemeMap h)
    (hg : g ≫ ((ofSmall q).obj d).hom = ((ofSmall p).obj c).hom ≫ f)
    (hh : h ≫ ((ofSmall q).obj d).hom = ((ofSmall p).obj c).hom ≫ f) : g = h :=
  LisseEtale.hom_ext_of_comp (q.ofEtaleMap (ring d))
    (AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective e)))
    (hg.trans hh.symm)

/-- The projection of the base change of an affine étale scheme. -/
theorem exists_smallProj (d : q.spectrum.AffineEtale) :
    letI := f.algHom.toRingHom.toAlgebra
    ∃ g : (smallToLisse p).obj ((smallBaseChange f).obj d) ⟶ (smallToLisse q).obj d,
      schemeMap g = tensorFst p.ring d ∧
        g ≫ ((ofSmall q).obj d).hom = ((ofSmall p).obj ((smallBaseChange f).obj d)).hom ≫ f :=
  letI := f.algHom.toRingHom.toAlgebra
  exists_schemeMap_eq f (isPullback_tensorRing p.ring d).w

/-- The projections of the base changes of affine étale schemes. -/
def smallProj : smallBaseChange f ⋙ smallToLisse p ⟶ smallToLisse q where
  app d := (exists_smallProj f d).choose
  naturality d d' e := by
    let := f.algHom.toRingHom.toAlgebra
    obtain ⟨h₁, h₂⟩ := (exists_smallProj f d).choose_spec
    obtain ⟨h₃, h₄⟩ := (exists_smallProj f d').choose_spec
    refine hom_ext_of_schemeMap (f := f) ?_ ?_ ?_
    · have e₁ : schemeMap ((smallToLisse p).map ((smallBaseChange f).map e) ≫
          (exists_smallProj f d').choose) = Spec.map (ringMap ((smallBaseChange f).map e)) ≫
            tensorFst p.ring d' :=
        (schemeMap_comp _ _).trans (congrArg (_ ≫ ·) h₃)
      have e₂ : schemeMap ((exists_smallProj f d).choose ≫ (smallToLisse q).map e) =
          tensorFst p.ring d ≫ Spec.map (ringMap e) :=
        (schemeMap_comp _ _).trans (congrArg (· ≫ _) h₁)
      exact e₁.trans ((specMap_affineBaseChange_comp_fst q.ring p.ring e).trans e₂.symm)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₄).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f)
        (Over.w ((ofSmall p).map ((smallBaseChange f).map e))))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w ((ofSmall q).map e))).trans h₂)

/-- The projections are those of the fibre products of schemes. -/
theorem schemeMap_smallProj (d : q.spectrum.AffineEtale) :
    letI := f.algHom.toRingHom.toAlgebra
    schemeMap ((smallProj f).app d) = tensorFst p.ring d :=
  (exists_smallProj f d).choose_spec.1

/-- The projections are morphisms over `f`. -/
theorem smallProj_comp (d : q.spectrum.AffineEtale) :
    (smallProj f).app d ≫ ((ofSmall q).obj d).hom =
      ((ofSmall p).obj ((smallBaseChange f).obj d)).hom ≫ f :=
  (exists_smallProj f d).choose_spec.2

variable {R : Type} [CommRing R] (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))

variable (p) in
/-- The restriction of a sheaf to the small étale site of a scheme. -/
abbrev smallSheaf : Sheaf (Scheme.AffineEtale.topology p.spectrum) (ModuleCat.{0} R) :=
  (siteRestriction _ (lisseEtaleTopology S F) (smallToLisse p) R).obj K

/-- The map from the restriction to `q` to the direct image of the restriction to `p`. -/
def smallPushHom : (Scheme.AffineEtale.sheafEquiv _ _).functor.obj (smallSheaf q K) ⟶
    (EtaleSheaf.push R (schemeMap f)).obj
      ((Scheme.AffineEtale.sheafEquiv _ _).functor.obj (smallSheaf p K)) :=
  letI := f.algHom.toRingHom.toAlgebra
  affinePushHom (A := q.ring) (C := p.ring) (G := smallSheaf q K) (H := smallSheaf p K)
    (Functor.whiskerRight (NatTrans.op (smallProj f)) K.obj)

variable {f K}

/-- Morphisms to the base change of an affine étale scheme come from the lisse-étale site. -/
theorem exists_map_smallPushHom {c : p.spectrum.AffineEtale} {d : q.spectrum.AffineEtale}
    (b : (Scheme.AffineEtale.Spec _).obj c ⟶
      (schemeMap f).etaleBaseChange.obj ((Scheme.AffineEtale.Spec _).obj d)) :
    ∃ h : (smallToLisse p).obj c ⟶ (smallToLisse q).obj d,
      h ≫ ((ofSmall q).obj d).hom = ((ofSmall p).obj c).hom ≫ f ∧
        schemeMap h = b.left ≫ pullback.fst _ _ ∧ ∀ s : K.obj.obj (op ((smallToLisse q).obj d)),
          ((Scheme.AffineEtale.sheafEquiv _ _).functor.obj (smallSheaf p K)).obj.map b.op
            ((smallPushHom f K).hom.app _ ((affineSection (smallSheaf q K) d).hom s)) =
              (affineSection (smallSheaf p K) c).hom (K.obj.map h.op s) := by
  let := f.algHom.toRingHom.toAlgebra
  let e := (affineBaseChangeIso q.ring p.ring).app d
  obtain ⟨u, hu⟩ := (Scheme.AffineEtale.Spec p.spectrum).map_surjective (b ≫ e.inv)
  have hb : (Scheme.AffineEtale.Spec _).map u ≫ e.hom = b :=
    (congrArg (· ≫ e.hom) hu).trans ((Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) e.inv_hom_id).trans (Category.comp_id b)))
  refine ⟨(smallToLisse p).map u ≫ (smallProj f).app d, ?_, ?_, fun s ↦ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (smallProj_comp f d)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (Over.w ((ofSmall p).map u)))))
  · refine (schemeMap_comp _ _).trans ((congrArg (_ ≫ ·) (schemeMap_smallProj f d)).trans ?_)
    refine (congrArg (_ ≫ ·) (isPullback_tensorRing p.ring d).isoPullback_hom_fst.symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans congr(($hb).left ≫ pullback.fst _ _)
  · let L := (Scheme.AffineEtale.sheafEquiv _ _).functor.obj (smallSheaf p K)
    let t := (smallPushHom f K).hom.app _ ((affineSection (smallSheaf q K) d).hom s)
    refine congr(L.obj.map ($hb).op t).symm.trans ?_
    refine (Functor.map_comp_apply L.obj e.hom.op ((Scheme.AffineEtale.Spec _).map u).op t).trans ?_
    refine (congrArg (L.obj.map ((Scheme.AffineEtale.Spec _).map u).op) (map_affinePushHom
      (A := q.ring) (C := p.ring) (G := smallSheaf q K) (H := smallSheaf p K) _ d s)).trans ?_
    refine (map_affineSection u _).trans (congrArg (affineSection (smallSheaf p K) c).hom ?_)
    exact (Functor.map_comp_apply K.obj ((smallProj f).app d).op ((smallToLisse p).map u).op s).symm

/-- Morphisms of the lisse-étale site over `f` give morphisms to base changes. -/
theorem exists_etaleBaseChange_map {c : p.spectrum.AffineEtale} {d : q.spectrum.AffineEtale}
    {h : (smallToLisse p).obj c ⟶ (smallToLisse q).obj d}
    (hh : h ≫ ((ofSmall q).obj d).hom = ((ofSmall p).obj c).hom ≫ f) :
    ∃ b : (Scheme.AffineEtale.Spec _).obj c ⟶
        (schemeMap f).etaleBaseChange.obj ((Scheme.AffineEtale.Spec _).obj d),
      b.left ≫ pullback.fst _ _ = schemeMap h ∧ ∀ s : K.obj.obj (op ((smallToLisse q).obj d)),
        ((Scheme.AffineEtale.sheafEquiv _ _).functor.obj (smallSheaf p K)).obj.map b.op
          ((smallPushHom f K).hom.app _ ((affineSection (smallSheaf q K) d).hom s)) =
            (affineSection (smallSheaf p K) c).hom (K.obj.map h.op s) := by
  have e : schemeMap h ≫ d.hom = c.hom ≫ schemeMap f := by
    have e₁ : schemeMap h ≫ schemeMap ((ofSmall q).obj d).hom =
        schemeMap ((ofSmall p).obj c).hom ≫ schemeMap f :=
      (schemeMap_comp _ _).symm.trans ((congrArg schemeMap hh).trans (schemeMap_comp _ _))
    exact (congrArg (_ ≫ ·) (QuotientStack.specMap_algebraMap d)).symm.trans
      (e₁.trans (congrArg (· ≫ _) (QuotientStack.specMap_algebraMap c)))
  let b : (Scheme.AffineEtale.Spec _).obj c ⟶
      (schemeMap f).etaleBaseChange.obj ((Scheme.AffineEtale.Spec _).obj d) :=
    MorphismProperty.Over.homMk (pullback.lift (schemeMap h) c.hom e) (pullback.lift_snd _ _ _)
  obtain ⟨h', h₁, h₂, h₃⟩ := exists_map_smallPushHom (K := K) b
  obtain rfl : h' = h := hom_ext_of_schemeMap (h₂.trans (pullback.lift_fst _ _ _)) h₁ hh
  exact ⟨b, pullback.lift_fst _ _ _, h₃⟩

/-- A section over an étale scheme vanishes near the same points on both sites. -/
theorem vanishesAt_iff {c : p.spectrum.AffineEtale} {x : PrimeSpectrum (ring c)}
    {s : K.obj.obj (op ((smallToLisse p).obj c))} : Weil.VanishesAt K s x ↔
      x ∈ vanishingLocus ((affineSection (smallSheaf p K) c).hom s) := by
  let L := (Scheme.AffineEtale.sheafEquiv _ _).functor.obj (smallSheaf p K)
  constructor
  · rintro ⟨r, a, ha, ⟨y, rfl⟩, h⟩
    obtain ⟨c', ⟨i⟩⟩ := exists_iso_post (Y := Over.mk a) ha
    have h₁ : K.obj.map ((smallToLisse p).map c'.hom).op s = 0 := by
      refine congr(K.obj.map ($(Over.w i.inv)).op s).symm.trans ?_
      refine (Functor.map_comp_apply K.obj a.op i.inv.left.op s).trans ?_
      exact (congrArg (K.obj.map i.inv.left.op) h).trans (map_zero (K.obj.map i.inv.left.op).hom)
    refine ⟨_, (Scheme.AffineEtale.Spec _).map c'.hom, ?_,
      y.comap (LisseEtale.Hom.algHom i.hom.left).toRingHom,
      congrArg (fun a ↦ y.comap (LisseEtale.Hom.algHom a).toRingHom) (Over.w i.hom)⟩
    exact (map_affineSection (G := smallSheaf p K) c'.hom s).trans ((congrArg _ h₁).trans
      (map_zero (affineSection (smallSheaf p K) c'.left).hom.hom))
  · rintro ⟨T, a, h, y, rfl⟩
    obtain ⟨c', b, y, rfl⟩ := exists_affineEtale T y
    obtain ⟨u, hu⟩ := (Scheme.AffineEtale.Spec _).map_surjective (b ≫ a)
    refine ⟨_, (smallToLisse p).map u, isEtale_ofSmall_map u, ⟨y, congr(($hu).left y)⟩, ?_⟩
    have h₁ : (affineSection (smallSheaf p K) c').hom (K.obj.map ((smallToLisse p).map u).op s) =
        0 := by
      refine (map_affineSection (G := smallSheaf p K) u s).symm.trans ?_
      refine congr(L.obj.map ($hu).op ((affineSection (smallSheaf p K) c).hom s)).trans ?_
      refine (Functor.map_comp_apply L.obj a.op b.op _).trans ?_
      exact (congrArg (L.obj.map b.op) h).trans (map_zero (L.obj.map b.op).hom)
    exact congr($((affineSection (smallSheaf p K) c').hom_inv_id) _).symm.trans
      ((congrArg _ h₁).trans (map_zero (affineSection (smallSheaf p K) c').inv.hom))

/-- If a sheaf is compatible with the inverse image along `p ⟶ q`, then its restriction to `p` is
the inverse image of its restriction to `q`. -/
theorem isIso_smallPushHom_of_isInverseImage (hK : Weil.IsInverseImage K f) :
    IsIso (((EtaleSheaf.pullPushAdj R (schemeMap f)).homEquiv _ _).symm (smallPushHom f K)) := by
  let L := (Scheme.AffineEtale.sheafEquiv _ _).functor.obj (smallSheaf p K)
  have hmap {X Y Z : LisseEtale S F} (f : X ⟶ Y) (g : Y ⟶ Z) (s : K.obj.obj (op Z)) :
      K.obj.map f.op (K.obj.map g.op s) = K.obj.map (f ≫ g).op s :=
    congr($(K.obj.map_comp g.op f.op) s).symm
  refine (EtaleSheaf.isIso_homEquiv_symm_iff _).2 ⟨fun c t x ↦ ?_, fun d s w hw ↦ ?_⟩
  · obtain ⟨r, r', a, b, g, s, ha, hb, ⟨y, hy⟩, w, h⟩ :=
      (hK ((ofSmall p).obj c).hom (𝟙 q) (((ofSmall p).obj c).hom ≫ f) (isEtale_ofSmall_hom c) .id
        (Category.comp_id _).symm x).1 ((affineSection (smallSheaf p K) c).inv t)
    obtain ⟨c', ⟨i⟩⟩ := exists_iso_post (Y := Over.mk a) ha
    obtain ⟨d, ⟨j⟩⟩ := exists_iso_ofSmall (Y := Over.mk b) hb
    have hi : i.inv.left ≫ a = (smallToLisse p).map c'.hom := Over.w i.inv
    have hj : j.hom.left ≫ ((ofSmall q).obj d).hom = b := Over.w j.hom
    have hh : (i.inv.left ≫ g ≫ j.hom.left) ≫ ((ofSmall q).obj d).hom =
        ((ofSmall p).obj c'.left).hom ≫ f := by
      have hc := Over.w ((ofSmall p).map c'.hom)
      rw [← hc, Category.assoc, Category.assoc, hj, ← w, ← Category.assoc, hi]
      exact (Category.assoc _ _ _).symm
    obtain ⟨e, -, he⟩ := exists_etaleBaseChange_map (K := K) hh
    refine ⟨c'.left, c'.hom, d,
      (affineSection (smallSheaf q K) d).hom (K.obj.map j.inv.left.op s), e, ?_, ?_⟩
    · exact ⟨y.comap (LisseEtale.Hom.algHom i.hom.left).toRingHom, (congrArg (fun a ↦
        y.comap (LisseEtale.Hom.algHom a).toRingHom) (Over.w i.hom)).trans hy⟩
    · have hj' : j.hom.left ≫ j.inv.left = 𝟙 r' := congrArg Over.Hom.left j.hom_inv_id
      have e₁ : K.obj.map (i.inv.left ≫ g ≫ j.hom.left).op (K.obj.map j.inv.left.op s) =
          K.obj.map ((smallToLisse p).map c'.hom).op
            ((affineSection (smallSheaf p K) c).inv t) := by
        rw [hmap, Category.assoc, Category.assoc, hj', Category.comp_id, ← hmap, ← h]
        exact (hmap i.inv.left a _).trans (congrArg (fun f ↦ K.obj.map f.op _) hi)
      refine (he _).trans ((congrArg _ e₁).trans
        ((map_affineSection (G := smallSheaf p K) c'.hom _).symm.trans (congrArg (L.obj.map _) ?_)))
      exact congr($((affineSection (smallSheaf p K) c).inv_hom_id) t)
  · obtain ⟨c, b, w, rfl⟩ := exists_affineEtale _ w
    obtain ⟨h, h₁, h₂, h₃⟩ := exists_map_smallPushHom (K := K) b
    obtain ⟨s, rfl⟩ : ∃ s₀, (affineSection (smallSheaf q K) d).hom s₀ = s :=
      ⟨_, congr($((affineSection (smallSheaf q K) d).inv_hom_id) s)⟩
    have h₄ := (mem_vanishingLocus_map b).2 hw
    rw [h₃ s] at h₄
    have h₅ := vanishesAt_iff.1 ((hK ((ofSmall p).obj c).hom ((ofSmall q).obj d).hom h
      (isEtale_ofSmall_hom c) (isEtale_ofSmall_hom d) h₁.symm w).2 s (vanishesAt_iff.2 h₄))
    rwa [show pullback.fst _ (schemeMap f) (b.left w) =
      w.comap (LisseEtale.Hom.algHom h).toRingHom from congr($h₂ w).symm]

/-- If a sheaf is compatible with inverse images, then its restriction to `p` is the inverse image
of its restriction to `q`. -/
theorem isIso_smallPushHom (hK : IsCartesian S F R K) :
    IsIso (((EtaleSheaf.pullPushAdj R (schemeMap f)).homEquiv _ _).symm (smallPushHom f K)) :=
  isIso_smallPushHom_of_isInverseImage (hK f)

variable (p) in
/-- The scheme `p`, as an affine étale scheme over `p`. -/
abbrev smallSelf : p.spectrum.AffineEtale :=
  smallOfAlgebra p p.ring

/-- The structure morphism of the scheme `p` over `p` is the identity on points. -/
theorem comap_smallSelf (T : PrimeSpectrum p.ring) :
    T.comap (LisseEtale.Hom.algHom ((ofSmall p).obj (smallSelf p)).hom).toRingHom = T :=
  PrimeSpectrum.ext (Ideal.ext fun a ↦ by
    refine Eq.to_iff (congrArg (· ∈ T.asIdeal) ?_)
    exact algebraMap_smallOfAlgebra p.ring a)

/-- If the restriction of a sheaf to `p` is the inverse image of its restriction to `q`, then its
sections on `p` and `q` are compatible with the inverse image along `p ⟶ q`. -/
theorem isInverseImageOnSections_of_isIso
    (h : IsIso (((EtaleSheaf.pullPushAdj R (schemeMap f)).homEquiv _ _).symm (smallPushHom f K))) :
    Weil.IsInverseImageOnSections K f := fun T ↦ by
  let L := (Scheme.AffineEtale.sheafEquiv _ _).functor.obj (smallSheaf p K)
  have hmap {X Y Z : LisseEtale S F} (f : X ⟶ Y) (g : Y ⟶ Z) (s : K.obj.obj (op Z)) :
      K.obj.map f.op (K.obj.map g.op s) = K.obj.map (f ≫ g).op s :=
    congr($(K.obj.map_comp g.op f.op) s).symm
  obtain ⟨h₁, h₂⟩ := (EtaleSheaf.isIso_homEquiv_symm_iff _).1 h
  let x := ((ofSmall p).obj (smallSelf p)).hom
  refine ⟨fun t ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨c, a, d, s, b, ⟨y, hy⟩, h₃⟩ :=
      h₁ (smallSelf p) ((affineSection (smallSheaf p K) _).hom (K.obj.map x.op t)) T
    obtain ⟨s, rfl⟩ : ∃ s₀, (affineSection (smallSheaf q K) d).hom s₀ = s :=
      ⟨_, congr($((affineSection (smallSheaf q K) d).inv_hom_id) s)⟩
    obtain ⟨g, hg, -, h₄⟩ := exists_map_smallPushHom (K := K) b
    refine ⟨_, _, ((ofSmall p).obj c).hom, ((ofSmall q).obj d).hom, g, s, isEtale_ofSmall_hom c,
      isEtale_ofSmall_hom d, ⟨y, ?_⟩, hg.symm, ?_⟩
    · refine (congrArg (fun v : (smallToLisse p).obj c ⟶ p ↦
        PrimeSpectrum.comap (LisseEtale.Hom.algHom v).toRingHom y)
          (Over.w ((ofSmall p).map a)).symm).trans ?_
      exact (congrArg (PrimeSpectrum.comap (LisseEtale.Hom.algHom x).toRingHom) hy).trans
        (comap_smallSelf T)
    · have h₅ := (ConcreteCategory.bijective_of_isIso (affineSection (smallSheaf p K) c).hom).1
        ((h₄ s).symm.trans (h₃.trans (map_affineSection (G := smallSheaf p K) a _)))
      refine Eq.trans ?_ h₅.symm
      exact (congrArg (fun f ↦ K.obj.map f.op t) (Over.w ((ofSmall p).map a)).symm).trans
        (hmap _ _ _).symm
  · let z := ((ofSmall q).obj (smallSelf q)).hom
    obtain ⟨g, hg, hg'⟩ := exists_schemeMap_eq f (c := smallSelf p) (d := smallSelf q)
      (φ := schemeMap f) ((congrArg (_ ≫ ·) (Spec.map_id _)).trans ((Category.comp_id _).trans
        ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (Spec.map_id _).symm))))
    obtain ⟨b, hb, h₃⟩ := exists_etaleBaseChange_map (K := K) hg'
    have e : K.obj.map g.op (K.obj.map z.op s) = K.obj.map x.op (K.obj.map f.op s) :=
      (hmap g z s).trans ((congrArg (fun f ↦ K.obj.map f.op s) hg').trans (hmap x f s).symm)
    have h₄ : Weil.VanishesAt K (K.obj.map g.op (K.obj.map z.op s)) T :=
      e ▸ Weil.vanishesAt_map x ((comap_smallSelf T).symm ▸ hs)
    have h₅ := h₂ _ _ (b.left T) ((mem_vanishingLocus_map (F := L) b).1
      ((h₃ (K.obj.map z.op s)) ▸ vanishesAt_iff.1 h₄))
    have h₆ := Weil.vanishesAt_of_map (isEtale_ofSmall_hom (smallSelf q)) (vanishesAt_iff.2 h₅)
    refine (congrArg (Weil.VanishesAt K s) ((comap_smallSelf _).trans ?_)).mp h₆
    exact congr($(hb.trans hg) T)

end WeightDuality
