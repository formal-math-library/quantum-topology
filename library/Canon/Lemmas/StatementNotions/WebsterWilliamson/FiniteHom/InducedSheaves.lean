import Canon.Lemmas.CategoryTheory.Sites.InducedMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.SmallSite
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.CartesianSheaf
import Canon.Lemmas.WeightDuality.InducedSheaf

/-!
# Sheaves on a quotient stack come from small étale sites

Let `K` be a sheaf on the lisse-étale site of a quotient stack that is compatible with inverse
images. Over every affine scheme `p` of the site, `K` is induced from the small étale site of `p`.

## Main results

* `WebsterWilliamson.IsCartesian.isInducedOver`
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]

instance {C : Type*} [Category* C] [EssentiallySmall.{0} C] (c : C) :
    EssentiallySmall.{0} (Over c) :=
  inferInstanceAs (EssentiallySmall.{0} (CostructuredArrow (𝟭 _) c))

instance (p : LisseEtale S F) :
    ((lisseEtaleTopology S F).over p).WEqualsLocallyBijective (ModuleCat.{0} R) :=
  .ofEssentiallySmall _

/-- A sieve over an object is a covering, if it contains étale morphisms that meet every point. -/
theorem mem_over_lisseEtaleTopology {p : LisseEtale S F} {Y : Over p} {T : Sieve Y}
    (h : ∀ P : PrimeSpectrum Y.left.ring, ∃ (q : LisseEtale S F) (f : q ⟶ Y.left),
      T (Over.homMk f : Over.mk (f ≫ Y.hom) ⟶ Y) ∧ LisseEtale.IsEtale f ∧
        P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom)) :
    T ∈ (lisseEtaleTopology S F).over p Y := fun P ↦
  let ⟨q, f, h, h'⟩ := h P
  ⟨q, f, (Sieve.overEquiv_iff T f).2 h, h'⟩

variable {p : LisseEtale S F}

variable (p) in
/-- The étale schemes over an object of the lisse-étale site. -/
abbrev smallToLisse : p.spectrum.AffineEtale ⥤ LisseEtale S F :=
  ofSmall p ⋙ Over.forget p

/-- An étale morphism to an étale scheme over `p` comes from the small étale site. -/
theorem exists_iso_post {c : p.spectrum.AffineEtale} {Y : Over ((smallToLisse p).obj c)}
    (hY : LisseEtale.IsEtale Y.hom) :
    ∃ U : Over c, Nonempty (Y ≅ (Over.post (smallToLisse p)).obj U) := by
  let Z : Over p := Over.mk (Y.hom ≫ ((ofSmall p).obj c).hom)
  obtain ⟨U, ⟨i⟩⟩ := exists_iso_ofSmall (Y := Z) (hY.comp (isEtale_ofSmall_hom c))
  let b : Z ⟶ (ofSmall p).obj c := Over.homMk Y.hom
  obtain ⟨f, hf⟩ := (ofSmall p).map_surjective (i.inv ≫ b)
  have h : i.hom ≫ (ofSmall p).map f = b := by rw [hf, i.hom_inv_id_assoc]
  have h' : i.hom.left ≫ ((ofSmall p).map f).left = Y.hom := congrArg Over.Hom.left h
  let e : Y.left ≅ (smallToLisse p).obj U := (Over.forget p).mapIso i
  exact ⟨Over.mk f, ⟨Over.isoMk e h'⟩⟩

/-- A morphism between étale schemes over an object of the small étale site comes from a morphism
in the site. -/
theorem post_map_surjective {c : p.spectrum.AffineEtale} {U V : Over c}
    (f : (Over.post (smallToLisse p)).obj U ⟶ (Over.post (smallToLisse p)).obj V) :
    ∃ g, (Over.post (smallToLisse p)).map g = f := by
  let f' : (ofSmall p).obj U.left ⟶ (ofSmall p).obj V.left := Over.homMk f.left <|
    (congrArg (f.left ≫ ·) (Over.w ((ofSmall p).map V.hom))).symm.trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (Over.w f)).trans
        (Over.w ((ofSmall p).map U.hom))
  obtain ⟨g, hg⟩ := (ofSmall p).map_surjective f'
  refine ⟨Over.homMk g ((ofSmall p).map_injective ?_), Over.OverMorphism.ext congr(($hg).left)⟩
  rw [Functor.map_comp, hg]
  exact Over.OverMorphism.ext (Over.w f)

/-- If a sheaf is compatible with inverse images, then it comes from the small étale site of every
scheme. -/
theorem IsCartesian.isInducedOver {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (hK : IsCartesian S F R K) (c : p.spectrum.AffineEtale) :
    WeightDuality.IsInducedOver (smallToLisse p) c K := by
  intro L
  let q : LisseEtale S F := (smallToLisse p).obj c
  let H : Over c ⥤ Over q := Over.post (smallToLisse p)
  have : RepresentablyFlat H := representablyFlat_post (ofSmall p) c
  have hmap {X Y Z : LisseEtale S F} (f : X ⟶ Y) (g : Y ⟶ Z) (s : K.obj.obj (op Z)) :
      K.obj.map f.op (K.obj.map g.op s) = K.obj.map (f ≫ g).op s :=
    congr($(K.obj.map_comp g.op f.op) s).symm
  have hL := (((lisseEtaleTopology S F).overPullback (ModuleCat.{0} R) q).obj L).property
  let A : (Over q)ᵒᵖ ⥤ ModuleCat.{0} R := (Over.forget q).op ⋙ K.obj
  refine GrothendieckTopology.bijective_whiskerLeft_op.{0} (T := (lisseEtaleTopology S F).over q) H
    (A := A) (fun Y s ↦ ?_) (fun U t Y g h ↦ ?_) hL
  · let T : Sieve Y :=
      { arrows Y' a := ∃ (U : Over c) (g : Y' ⟶ H.obj U) (t : K.obj.obj (op (H.obj U).left)),
          K.obj.map a.left.op s = K.obj.map g.left.op t
        downward_closed := by
          rintro Y' Y'' a ⟨U, g, t, h⟩ b
          exact ⟨U, b ≫ g, t, (hmap b.left a.left s).symm.trans
            ((congrArg (K.obj.map b.left.op) h).trans (hmap b.left g.left t))⟩ }
    refine ⟨T, mem_over_lisseEtaleTopology fun P ↦ ?_, fun _ _ h ↦ h⟩
    obtain ⟨r, r', a, b, g, t, ha, hb, hP, e, h⟩ := ((hK Y.hom).sections P).1 s
    obtain ⟨U, ⟨i⟩⟩ := exists_iso_post (Y := Over.mk b) hb
    let g' : Over.mk (a ≫ Y.hom) ⟶ Over.mk b := Over.homMk g e.symm
    refine ⟨r, a, ⟨U, g' ≫ i.hom, K.obj.map i.inv.left.op t, h.trans ?_⟩, ha, hP⟩
    have e : (g' ≫ i.hom) ≫ i.inv = g' := by rw [Category.assoc, i.hom_inv_id, Category.comp_id]
    exact congr(K.obj.map ($e).left.op t).symm.trans (hmap (g' ≫ i.hom).left i.inv.left t).symm
  · let T : Sieve Y :=
      { arrows Y' a := ∃ (U' : Over c) (f : U' ⟶ U) (g' : Y' ⟶ H.obj U'),
          a ≫ g = g' ≫ H.map f ∧ K.obj.map (H.map f).left.op t = 0
        downward_closed := by
          rintro Y' Y'' a ⟨U', f, g', h, h'⟩ b
          exact ⟨U', f, b ≫ g', by rw [Category.assoc, h, Category.assoc], h'⟩ }
    refine ⟨T, mem_over_lisseEtaleTopology fun P ↦ ?_, fun _ _ h ↦ h⟩
    obtain ⟨r, b, hb, ⟨Q, hQ⟩, ht⟩ :=
      ((hK g.left).sections P).2 t
        ⟨_, 𝟙 _, .id, ⟨P, rfl⟩, (congrArg (K.obj.map _) h).trans (map_zero _)⟩
    obtain ⟨s, a, g', P', ha, e, rfl, -⟩ := hb.exists_pullback (f := g.left) P Q hQ.symm
    let Z : Over q := Over.mk (b ≫ (H.obj U).hom)
    obtain ⟨U', ⟨i⟩⟩ := exists_iso_post (Y := Z) (hb.comp (isEtale_ofSmall_map U.hom))
    let b' : Z ⟶ H.obj U := Over.homMk b
    let a' : Over.mk (a ≫ Y.hom) ⟶ Y := Over.homMk a
    let g'' : Over.mk (a ≫ Y.hom) ⟶ Z := Over.homMk g' <|
      (Category.assoc g' b _).symm.trans <| (congrArg (· ≫ _) e.symm).trans <|
        (Category.assoc a _ _).trans (congrArg (a ≫ ·) (Over.w g))
    obtain ⟨f, hf⟩ := post_map_surjective (i.inv ≫ b')
    refine ⟨s, a, ⟨U', f, g'' ≫ i.hom, ?_, ?_⟩, ha, P', rfl⟩
    · have h' : a' ≫ g = g'' ≫ b' := Over.OverMorphism.ext e
      rw [hf, Category.assoc, i.hom_inv_id_assoc]
      exact h'
    · rw [hf]
      exact (hmap i.inv.left b t).symm.trans ((congrArg (K.obj.map i.inv.left.op) ht).trans
        (map_zero _))

end WebsterWilliamson
