/-
The cells of images at an invisible point scale by ratios of weights on summands.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.FixedPoint
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.Invisible

/-!
# Weights at an invisible degree

At an invisible degree the cell of the image of every 1-morphism is diagonal and its scalar
depends only on the two summands.  When every degree is that of an image and images dominate, the
scalar is the ratio of weights on the summands.

## Main definitions

* `FarTopology.Fusion.Detection.weight`: the weights.

## Main results

* `FarTopology.Fusion.Detection.cellScalar_mul_weight`: the scalars are their ratios.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Detection

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)} {x : G} (hx : IsInvisible K x)

/-- The 2-morphism with one entry between basis vectors of the same ends. -/
def entry {a a' : GradedTwoVect k G} {f g : a ⟶ a'} {b : f.basis} {c : g.basis}
    (e : SameEnds f g b c) : f ⟶ g :=
  ⟨fun p q => if p = b ∧ q = c then 1 else 0, fun p q hne => if_neg fun h => hne (by
    obtain ⟨rfl, rfl⟩ := h
    exact e)⟩

/-- The cell of an image at the point of `x`. -/
abbrev imageCell {d d' : Z} (f : d ⟶ d') :
    (tensorAssociator k G).tensorHom (K.map f) (𝟙 (point x)) ≫
        TwistedCentre.appHom (K.halfBraiding d') (point x) ≅
      TwistedCentre.appHom (K.halfBraiding d) (point x) ≫
        (tensorAssociator k G).tensorHom (𝟙 (point x)) (K.map f) :=
  K.cell f (point x)

include hx in
/-- The half-braiding of an image fixes summands at an invisible degree. -/
theorem fixes_image (d : Z) :
    Fixes x (TwistedCentre.appHom (K.halfBraiding d) (point x)) :=
  fixes_appHom (hx.perm_eq d)

/-- The scalar of the cell of an image at a basis vector. -/
def cellScalar {d d' : Z} (f : d ⟶ d') (b : (K.map f).basis) : k :=
  cellMat (fixes_image hx d) (fixes_image hx d') (imageCell f) b b

/-- The matrix of the cell of an image is diagonal. -/
theorem cellMat_image {d d' : Z} (f : d ⟶ d') (b c : (K.map f).basis) :
    cellMat (fixes_image hx d) (fixes_image hx d') (imageCell f) b c =
      if b = c then cellScalar hx f b else 0 := by
  have h := sum_cellMat (fixes_image hx d) (fixes_image hx d') (γ := imageCell f)
    (δ := imageCell f)
    (hx (entry (SameEnds.refl c))) b c
  simp only [entry, Hom₂.mat_mk] at h
  by_cases hbc : b = c
  · subst hbc
    rw [if_pos rfl]
    rfl
  · rw [if_neg hbc]
    simpa [hbc] using h.symm

/-- The scalar depends only on the ends. -/
theorem cellScalar_eq {d d' : Z} {f f' : d ⟶ d'} {b : (K.map f).basis} {c : (K.map f').basis}
    (e : SameEnds (K.map f) (K.map f') b c) : cellScalar hx f b = cellScalar hx f' c := by
  have h := sum_cellMat (fixes_image hx d) (fixes_image hx d') (γ := imageCell f)
    (δ := imageCell f') (hx (entry e)) b c
  simp only [entry, Hom₂.mat_mk] at h
  rw [cellScalar, cellScalar]
  simpa [cellMat_image hx] using h.symm

/-- The cell of an image at an invisible point only relabels and scales. -/
theorem imageCell_eq_monoHom {d d' : Z} (f : d ⟶ d') :
    ∃ hs ht, (imageCell (K := K) (x := x) f).hom =
      monoHom ((srcEquiv (fixes_image hx d') (K.map f)).trans
        (tgtEquiv (fixes_image hx d) (K.map f)).symm)
        (fun p => cellScalar hx f (srcEquiv (fixes_image hx d') (K.map f) p)) hs ht :=
  hom_eq_monoHom (fixes_image hx d) (fixes_image hx d') (cellMat_image hx f)

/-- The scalar does not vanish. -/
theorem cellScalar_ne_zero {d d' : Z} (f : d ⟶ d') (b : (K.map f).basis) :
    cellScalar hx f b ≠ 0 := by
  obtain ⟨hs, ht, e⟩ := imageCell_eq_monoHom hx f
  exact coeff_ne_zero (imageCell f) e ((srcEquiv (fixes_image hx d') (K.map f)).symm b)

/-- The scalars multiply along composites. -/
theorem cellScalar_comp {d d' d'' : Z} (f : d ⟶ d') (g : d' ⟶ d'') {l : d ⟶ d''}
    (p : (K.map f ≫ K.map g).basis) (r : (K.map l).basis)
    (hs : (K.map l).src r = (K.map f).src p.fst) (ht : (K.map l).tgt r = (K.map g).tgt p.snd) :
    cellScalar hx l r = cellScalar hx f p.fst * cellScalar hx g p.snd := by
  let mc := K.mapComp f g
  obtain ⟨q, hq⟩ : ∃ q, mc.hom.mat q p ≠ 0 := by
    by_contra hne
    push Not at hne
    have h1 : (mc.inv ≫ mc.hom).mat p p = (1 : k) := by rw [mc.inv_hom_id, id_mat, if_pos rfl]
    rw [comp_mat, Finset.sum_eq_zero fun q _ => by rw [hne, mul_zero]] at h1
    exact zero_ne_one h1
  obtain ⟨e₁, e₂⟩ := mc.hom.ends hq
  have hv := cellMat_compCell (fixes_image hx d) (fixes_image hx d') (fixes_image hx d'')
    (K.cell f) (K.cell g)
    (cellMat_image hx f) (cellMat_image hx g)
  have h := sum_cellMat (fixes_image hx d) (fixes_image hx d'') (γ := imageCell (f ≫ g))
    (δ := compCell (K.cell f) (K.cell g) (point x)) (K.cell_comp f g (point x)) q p
  replace h :=
    (Finset.sum_congr rfl fun r _ => congrArg (mc.hom.mat q r * ·) (hv r p)).symm.trans h
  simp only [cellMat_image hx, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  rw [mul_comm (cellScalar hx (f ≫ g) q)] at h
  rw [mul_left_cancel₀ hq h]
  exact cellScalar_eq hx ⟨hs.trans e₁.symm, ht.trans e₂.symm⟩

variable (hdom : ∀ ⦃b b' : Z⦄ (t : K.obj b ⟶ K.obj b'),
  ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t)

include hdom in
/-- Two summands of images of one degree are the ends of a vector of an image. -/
theorem exists_vector {d d' : Z} (q : Place (K.obj d) (K.obj d')) :
    ∃ (f : d ⟶ d') (b : (K.map f).basis), (K.map f).src b = q.1.1 ∧ (K.map f).tgt b = q.1.2 := by
  obtain ⟨f, e, p, hep⟩ := hdom (single q)
  obtain ⟨b, hb⟩ : ∃ b, e.mat () b ≠ 0 := by
    by_contra hne
    push Not at hne
    have h1 : (e ≫ p).mat () () = (1 : k) := by rw [hep, id_mat, if_pos rfl]
    rw [comp_mat, Finset.sum_eq_zero fun b _ => by rw [hne, zero_mul]] at h1
    exact zero_ne_one h1
  obtain ⟨h₁, h₂⟩ := e.ends hb
  exact ⟨f, b, h₁.symm, h₂.symm⟩

/-- The scalar between two summands of images of one degree. -/
def placeScalar {d d' : Z} (q : Place (K.obj d) (K.obj d')) : k :=
  cellScalar hx (exists_vector hdom q).choose (exists_vector hdom q).choose_spec.choose

/-- The scalar of a cell is that of its two summands. -/
theorem cellScalar_eq_placeScalar {d d' : Z} (f : d ⟶ d') (b : (K.map f).basis) :
    cellScalar hx f b = placeScalar hx hdom (place (K.map f) b) :=
  cellScalar_eq hx
    ⟨(exists_vector hdom (place (K.map f) b)).choose_spec.choose_spec.1.symm,
      (exists_vector hdom (place (K.map f) b)).choose_spec.choose_spec.2.symm⟩

/-- The scalars between summands multiply. -/
theorem placeScalar_mul {d d' d'' : Z} (q : Place (K.obj d) (K.obj d'))
    (r : Place (K.obj d') (K.obj d'')) (s : Place (K.obj d) (K.obj d''))
    (hqr : q.1.2 = r.1.1) (h₁ : s.1.1 = q.1.1) (h₂ : s.1.2 = r.1.2) :
    placeScalar hx hdom s = placeScalar hx hdom q * placeScalar hx hdom r :=
  have hq := (exists_vector hdom q).choose_spec.choose_spec
  have hr := (exists_vector hdom r).choose_spec.choose_spec
  have hs := (exists_vector hdom s).choose_spec.choose_spec
  cellScalar_comp hx _ _ (Meet.mk _ _ (hq.2.trans (hqr.trans hr.1.symm))) _
    (hs.1.trans (h₁.trans hq.1.symm)) (hs.2.trans (h₂.trans hr.2.symm))

variable (hcov : ∀ g : G, ∃ (d : Z) (i : (K.obj d).ι), (K.obj d).deg i = g)

/-- The place from the chosen summand in the degree of `i` to `i`. -/
def basePlace (d : Z) (i : (K.obj d).ι) :
    Place (K.obj (hcov ((K.obj d).deg i)).choose) (K.obj d) :=
  ⟨((hcov ((K.obj d).deg i)).choose_spec.choose, i),
    (hcov ((K.obj d).deg i)).choose_spec.choose_spec.symm⟩

/-- The weight of a summand of an image. -/
def weight (d : Z) (i : (K.obj d).ι) : k :=
  placeScalar hx hdom (basePlace hcov d i)

/-- The weight does not vanish. -/
theorem weight_ne_zero (d : Z) (i : (K.obj d).ι) : weight hx hdom hcov d i ≠ 0 :=
  cellScalar_ne_zero hx _ _

/-- **The scalars of the cells of images are ratios of weights.** -/
theorem cellScalar_mul_weight {d d' : Z} (f : d ⟶ d') (b : (K.map f).basis) :
    weight hx hdom hcov d ((K.map f).src b) * cellScalar hx f b =
      weight hx hdom hcov d' ((K.map f).tgt b) := by
  rw [cellScalar_eq_placeScalar hx hdom]
  have key : ∀ (g g' : G), g = g' → ∀ (i : (K.obj (hcov g).choose).ι)
      (j : (K.obj (hcov g').choose).ι), i = (hcov g).choose_spec.choose →
      j = (hcov g').choose_spec.choose →
      ∀ (z : (K.obj d').ι) (h : (K.obj d').deg z = (K.obj (hcov g).choose).deg i)
        (h' : (K.obj d').deg z = (K.obj (hcov g').choose).deg j),
      placeScalar hx hdom ⟨(i, z), h⟩ = placeScalar hx hdom ⟨(j, z), h'⟩ := by
    rintro g _ rfl i j rfl rfl z h h'
    rfl
  exact (placeScalar_mul hx hdom (basePlace hcov d ((K.map f).src b)) (place (K.map f) b)
    ⟨((hcov _).choose_spec.choose, (K.map f).tgt b),
      ((K.map f).deg_tgt b).trans (hcov _).choose_spec.choose_spec.symm⟩ rfl rfl rfl).symm.trans
    (key _ _ ((K.map f).deg_tgt b).symm _ _ rfl rfl _ _ _)

end FarTopology.Fusion.Detection

end
