import Canon.Lemmas.CategoryTheory.Abelian.NoetherianEpi
import Canon.Lemmas.EtaleDuality.PullIdentity
import Canon.Lemmas.EtaleDuality.SheafBaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.InducedTopology
import Canon.Lemmas.WeightDuality.InverseImage

/-!
# Inverse images along sections

Let `i : p ⟶ q` be a section of a map `π : q ⟶ p` of affine schemes over a quotient stack, and `K` a
sheaf on the lisse-étale site whose restriction to `p` is noetherian. If the restriction of `K` to
`q` is isomorphic to the inverse image of the restriction to `p` along `π`, by any isomorphism, then
the restriction of `K` to `p` is the inverse image of the restriction to `q` along `i`.

## Main results

* `WeightDuality.isIso_lissePull_of_comp_eq_id`: the theorem.
* `WeightDuality.vanishesAt_of_isIso_lissePull`: a section vanishes where its inverse image does.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry WebsterWilliamson QuotientStack EtaleDuality
open LisseEtale ComplementaryLemmas

noncomputable section

namespace WeightDuality

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p q : LisseEtale S F} {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- The restriction of a section along a composite. -/
theorem map_comp_section {X Y Z : LisseEtale S F} (f : X ⟶ Y) (g : Y ⟶ Z) (s : K.obj.obj (op Z)) :
    K.obj.map f.op (K.obj.map g.op s) = K.obj.map (f ≫ g).op s :=
  congr($(K.obj.map_comp g.op f.op) s).symm

variable (p) in
/-- The morphism to `p` from an affine étale scheme over `p`. -/
abbrev smallHom (c : p.spectrum.AffineEtale) : (smallToLisse p).obj c ⟶ p :=
  ((ofSmall p).obj c).hom

/-- Étale morphisms are isomorphic to those of the small étale site. -/
theorem exists_smallToLisse {p' : LisseEtale S F} {a : p' ⟶ p} (ha : LisseEtale.IsEtale a) :
    ∃ (c : p.spectrum.AffineEtale) (i : p' ⟶ (smallToLisse p).obj c)
      (j : (smallToLisse p).obj c ⟶ p'), i ≫ j = 𝟙 p' ∧ j ≫ a = smallHom p c := by
  obtain ⟨c, ⟨i⟩⟩ := exists_iso_ofSmall (Y := Over.mk a) ha
  exact ⟨c, i.hom.left, i.inv.left, congrArg Over.Hom.left i.hom_inv_id, Over.w i.inv⟩

/-- If the restriction of a sheaf to `p` is the inverse image of its restriction to `q`, then a
section on an étale scheme over `q` vanishes near the points where its inverse image vanishes. -/
theorem vanishesAt_of_isIso_lissePull {f : p ⟶ q} (h : IsIso ((lissePull f R).app K))
    {p' q' : LisseEtale S F} {a : p' ⟶ p} {b : q' ⟶ q} {g : p' ⟶ q'} (ha : LisseEtale.IsEtale a)
    (hb : LisseEtale.IsEtale b) (w : g ≫ b = a ≫ f) {s : K.obj.obj (op q')}
    {T : PrimeSpectrum p'.ring} (hs : Weil.VanishesAt K (K.obj.map g.op s) T) :
    Weil.VanishesAt K s (T.comap g.algHom.toRingHom) := by
  obtain ⟨c, i, i', hi, hi'⟩ := exists_smallToLisse ha
  obtain ⟨d, j, j', hj, hj'⟩ := exists_smallToLisse hb
  have hg : (i' ≫ g ≫ j) ≫ smallHom q d = smallHom p c ≫ f := by
    rw [← hj', ← hi']
    simp only [Category.assoc, reassoc_of% hj, w]
  obtain ⟨e, he, he'⟩ := exists_etaleBaseChange_map (K := K) hg
  have h₁ : (T.comap i.algHom.toRingHom).comap i'.algHom.toRingHom = T :=
    congrArg (fun v : p' ⟶ p' ↦ T.comap v.algHom.toRingHom) hi
  have h₂ : K.obj.map (i' ≫ g ≫ j).op (K.obj.map j'.op s) = K.obj.map i'.op (K.obj.map g.op s) := by
    rw [map_comp_section, map_comp_section, Category.assoc, Category.assoc, hj, Category.comp_id]
  have h₃ := vanishesAt_iff.1 (Weil.vanishesAt_map i' (h₁.symm ▸ hs))
  rw [← h₂, ← he' (K.obj.map j'.op s)] at h₃
  have h₄ := vanishesAt_iff.2 (((EtaleSheaf.isIso_homEquiv_symm_iff (smallPushHom f K)).1 h).2 d _ _
    ((mem_vanishingLocus_map e).1 h₃))
  have h₅ := Weil.vanishesAt_map (T := T.comap g.algHom.toRingHom) j (s := K.obj.map j'.op s)
    ((congrArg (Weil.VanishesAt K _) ?_).mp h₄)
  · rwa [map_comp_section, hj, op_id, K.obj.map_id] at h₅
  · refine congr($he (T.comap i.algHom.toRingHom)).trans ?_
    refine congrArg (fun v : p' ⟶ _ ↦ T.comap v.algHom.toRingHom) (?_ : i ≫ i' ≫ g ≫ j = g ≫ j)
    rw [← Category.assoc, hi, Category.id_comp]

/-- The map from the inverse image along a section of a map is an epimorphism. -/
theorem epi_lissePull {i : p ⟶ q} {π : q ⟶ p} (h : i ≫ π = 𝟙 p) :
    Epi ((lissePull i R).app K) := by
  refine EtaleSheaf.epi_homEquiv_symm fun c t ↦ ?_
  obtain ⟨q', h', f', hh', hq', -⟩ := (isEtale_ofSmall_hom c).exists_isPullback π
  obtain ⟨d, j, j', hj, hj'⟩ := exists_smallToLisse hh'
  let x : (smallToLisse p).obj c ⟶ p := smallHom p c
  have hx : (x ≫ i) ≫ π = 𝟙 _ ≫ x := by
    rw [Category.assoc, h, Category.comp_id, Category.id_comp]
  let g : (smallToLisse p).obj c ⟶ q' := hq'.lift (x ≫ i) (𝟙 _) hx
  have hg : (g ≫ j) ≫ smallHom q d = smallHom p c ≫ i := by
    rw [← hj', Category.assoc, reassoc_of% hj]
    exact hq'.lift_fst _ _ _
  obtain ⟨b, -, hb⟩ := exists_etaleBaseChange_map (K := K) hg
  let r : (smallToLisse q).obj d ⟶ (smallToLisse p).obj c := j' ≫ f'
  let t' : K.obj.obj (op ((smallToLisse p).obj c)) := (affineSection (smallSheaf p K) c).inv t
  have hr : j ≫ j' ≫ f' = f' := by rw [reassoc_of% hj]
  have e : (g ≫ j) ≫ r = 𝟙 _ :=
    (Category.assoc g j r).trans ((congrArg (g ≫ ·) hr).trans (hq'.lift_snd _ _ _))
  have e' : K.obj.map (g ≫ j).op (K.obj.map r.op t') = t' := by
    rw [map_comp_section, e, op_id, K.obj.map_id]
    rfl
  exact ⟨_, (affineSection (smallSheaf q K) d).hom (K.obj.map r.op t'), b, (hb _).trans
    ((congrArg _ e').trans congr($((affineSection (smallSheaf p K) c).inv_hom_id) t))⟩

/-- If the restriction to `q` is isomorphic to the inverse image of the restriction to `p`, then the
restriction to `p` is the inverse image along a section. -/
theorem isIso_lissePull_of_comp_eq_id {i : p ⟶ q} {π : q ⟶ p} (h : i ≫ π = 𝟙 p)
    [IsNoetherianObject ((lisseToSmall p R).obj K)]
    (e : (EtaleSheaf.pull R (schemeMap π)).obj ((lisseToSmall p R).obj K) ≅
      (lisseToSmall q R).obj K) : IsIso ((lissePull i R).app K) := by
  have w : schemeMap i ≫ schemeMap π = 𝟙 _ := by
    rw [← schemeMap_comp, h]
    exact Spec.map_id _
  let e' : (EtaleSheaf.pull R (schemeMap i)).obj ((lisseToSmall q R).obj K) ≅
      (lisseToSmall p R).obj K := (EtaleSheaf.pull R (schemeMap i)).mapIso e.symm ≪≫
    ((EtaleSheaf.pullComp w).app _).symm ≪≫ (EtaleSheaf.pullId R _).app _
  have := epi_lissePull (K := K) h
  have : IsIso (e'.inv ≫ (lissePull i R).app K) :=
    have : Epi (e'.inv ≫ (lissePull i R).app K) := epi_comp _ _
    isIso_of_epi_of_isNoetherianObject _
  exact IsIso.of_isIso_comp_left e'.inv _

end WeightDuality
