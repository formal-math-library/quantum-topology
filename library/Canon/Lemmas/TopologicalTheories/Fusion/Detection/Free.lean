/-
No conjugation fixes a point of a nondegenerate source.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Centre
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.CentrePotential
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.TransparentNatural
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.TransparentTensor
import Canon.Lemmas.TopologicalTheories.Fusion.NondegenerateDetection
import Canon.Lemmas.TopologicalTheories.Fusion.Relift.Object
import Canon.Lemmas.TopologicalTheories.Fusion.Relift.PointBraiding

/-!
# Nondegeneracy frees the point

A degree whose conjugation fixes the point is invisible and central.  The quotient of the
scalars of an image in that degree by the reciprocal of the mirror is symmetric, so the half-braided
point is an image `K y`; the double half-braidings of `K y` are then trivialised, `y` carries an
object of the sylleptic centre and, the source being nondegenerate, lies in the component of the
unit, so the degree is the unit.

## Main results

* `FarTopology.Fusion.Detection.eq_one_of_pointConj_eq`: the degree is one.
-/

universe z w v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Detection

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type z} [Field k] {G : Type} [Group G]
  {ω : (Fin 4 → G) → kˣ} {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z]
  {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)}

variable (hdom : ∀ ⦃b b' : Z⦄ (t : K.obj b ⟶ K.obj b'),
    ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t)
  (hcov : ∀ g : G, ∃ (d : Z) (i : (K.obj d).ι), (K.obj d).deg i = g)

/-- The mirrors of two invisible degrees are interchanged. -/
theorem mirror_div_mirror {x x' : G} (hx : IsInvisible K x) (hx' : IsInvisible K x') (g : G) :
    mirror hx' hdom hcov x g * mirror hx hdom hcov x' g =
      mirror hx' hdom hcov g x * mirror hx hdom hcov g x' := by
  obtain ⟨d, i, rfl⟩ := hcov g
  have hc : ∀ {x : G}, IsInvisible K x → x⁻¹ * (K.obj d).deg i * x = (K.obj d).deg i :=
    fun hx => by rw [mul_assoc, ← (hx.mem_center hcov _).eq, inv_mul_cancel_left]
  have e₁ := coeff_div_coeff hx' hdom hcov d i x
  have e₂ := coeff_div_coeff hx hdom hcov d i x'
  rw [hx.perm_eq, hc hx, div_self (weight_ne_zero hx' hdom hcov d i), mul_one] at e₁
  rw [hx'.perm_eq, hc hx', div_self (weight_ne_zero hx hdom hcov d i), mul_one] at e₂
  have := TwistedCentre.coeff_ne_zero' (K.halfBraiding d) x x' i
  have := TwistedCentre.coeff_ne_zero' (K.halfBraiding d) x' x i
  have := mirror_ne_zero hx hdom hcov x' ((K.obj d).deg i)
  have := mirror_ne_zero hx' hdom hcov x ((K.obj d).deg i)
  field_simp at e₁ e₂
  have h : TwistedCentre.coeff (K.halfBraiding d) x x' i ≠ 0 := by assumption
  refine mul_left_cancel₀ h ?_
  grind

variable [IsAlgClosed k] [Fintype G] [∀ a b : Z, Preadditive (a ⟶ b)]
  [∀ a b : Z, Linear k (a ⟶ b)]

/-- **No conjugation fixes a point of a nondegenerate source.** -/
theorem eq_one_of_pointConj_eq [∀ b b' : Z, IsIdempotentComplete (b ⟶ b')] (D : PointData K)
    (hK : K.toPseudofunctor.IsLinear k) (hMZ : MZ.IsLinear k) (hG : (Fintype.card G : k) ≠ 0)
    (hsplit : SeparableMonadsSplit Z) (hnd : IsNondegenerate k Br)
    (hdom : ∀ ⦃b b' : Z⦄ (t : K.obj b ⟶ K.obj b'),
      ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t)
    (hcov : ∀ g : G, ∃ (d : Z) (i : (K.obj d).ι), (K.obj d).deg i = g)
    {x : G} (hfix : pointConj K D.r x = D.r) : x = 1 := by
  have hinv := fun {x : G} (h : x ∈ pointStabilizer D.r) =>
    Relift.isInvisible_of_mem_stabilizer D hK hMZ hG h
  have hx : IsInvisible K x := hinv hfix
  obtain ⟨b, i, hi⟩ := hcov x
  let β : G → G → kˣ := fun g g' => (Units.mk0 _ (mirror_ne_zero hx hdom hcov g g'))⁻¹
  have hβ : ∀ g g' g'', TwistedCentre.twist ω x g g' g'' *
      ((β g (g' * g'') : k) * β g' g'') = (β (g * g') g'' : k) * β g g' := fun g g' g'' => by
    have := mirror_cocycle hx hdom hcov g g' g''
    have := mirror_ne_zero hx hdom hcov g (g' * g'')
    have := mirror_ne_zero hx hdom hcov g' g''
    have := mirror_ne_zero hx hdom hcov (g * g') g''
    have := mirror_ne_zero hx hdom hcov g g'
    simp only [β, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
    grind
  let h' := TwistedCentre.pointBraiding ω hω (fun g => (hx.mem_center hcov g).eq.symm) β hβ
  obtain ⟨y, f, e, hef⟩ := Relift.exists_equivalence_of_symmetric D hK hMZ hG hdom hcov hsplit i h'
    () (fun (_ : Unit) => rfl) hi.symm fun x' hx' g => by
      have hx'' : IsInvisible K x' := hinv hx'
      have e₁ := coeff_div_coeff hx'' hdom hcov b i g
      have hs := mirror_div_mirror hdom hcov hx hx'' g
      have hg : g⁻¹ * (K.obj b).deg i * g = x := by
        rw [hi, mul_assoc, (hx.mem_center hcov g).eq, inv_mul_cancel_left]
      rw [hg, hi] at e₁
      ext
      simp only [Relift.ratio, Relift.weightUnit, dif_pos hx'', Units.val_mul,
        Units.val_div_eq_div_val, Units.val_mk0, h', TwistedCentre.coeff_pointBraiding, β,
        Units.val_inv_eq_inv_val]
      have := TwistedCentre.coeff_ne_zero' (K.halfBraiding b) g x' i
      have := mirror_ne_zero hx'' hdom hcov g x
      have := weight_ne_zero hx'' hdom hcov b i
      have := mirror_ne_zero hx hdom hcov g x'
      have := mirror_ne_zero hx hdom hcov x' g
      field_simp at e₁ ⊢
      grind
  have hb := bijective_of_equivalence e
  obtain ⟨v₀, -⟩ := hb.2.2 ()
  have huniq : ∀ l : (K.obj y).ι, l = e.hom.src v₀ := fun l => by
    obtain ⟨v, rfl⟩ := hb.1.2 l
    exact congrArg _ (hb.2.1 (Subsingleton.elim (α := Unit) _ _))
  have hdeg : (K.obj y).deg (e.hom.src v₀) = x := (e.hom.deg_tgt v₀).symm
  obtain ⟨φ, hφ₀, hφ'⟩ := exists_potential_of_hom huniq (j := ()) (fun (_ : Unit) => rfl) f
    (hef ▸ hb.1)
  have hφ : ∀ g g', TwistedCentre.coeff (K.halfBraiding y) g g' (e.hom.src v₀) *
      mirror hx hdom hcov g g' * φ (g * g') = φ g * φ g' := fun g g' => by
    have h1 := hφ' g g'
    simp only [h', TwistedCentre.coeff_pointBraiding, β, Units.val_inv_eq_inv_val,
      Units.val_mk0] at h1
    have := mirror_ne_zero hx hdom hcov g g'
    field_simp at h1
    linear_combination -h1
  have := fun b b' => D.full_lift hK hMZ hG b b'
  have := fun b b' => D.faithful_lift hK hMZ hG b b'
  let t : ∀ d, (K.halfBraiding y).app (K.obj d) ≫ (K.halfBraiding d).app (K.obj y) ≅ 𝟙 _ :=
    fun d => trivialise hx huniq hdeg hdom hcov hφ₀ d
  obtain ⟨a, ha⟩ := Descent.exists_syllepticCentre K y t
    (fun d => cellCompatible_trivialise hx huniq hdeg hdom hcov hφ₀ hφ d)
    (fun g => trivialise_natural hx huniq hdeg hdom hcov hφ₀ g)
    (fun d d' => exists_tensorCell_eq_factorsCell hx hdom hcov y _ huniq hdeg hφ₀ hφ t
      (fun d => (scalesBy_trivialise hx huniq hdeg hdom hcov hφ₀ d).congr fun p => by
        rw [trivialScalar, huniq p.1]) d d')
  subst ha
  have hne : ∀ {b b' : Z} (g : b ⟶ b'), ¬IsZero g → Nonempty (K.map g).basis := fun g hg => by
    rw [← not_isEmpty_iff]
    intro he
    refine hg ((IsZero.iff_id_eq_zero _).2 (D.faithful _ _ g g ?_))
    exact hom₂_ext fun p _ => he.elim p
  obtain ⟨g, hg⟩ := exists_hom_unit_of_centre hnd a fun hz => by
    have := hK.additive a.obj a.obj
    have h0 : IsZero (K.map (𝟙 a.obj)) := (K.toPseudofunctor.mapFunctor _ _).map_isZero hz
    have h1 := congrArg (fun η : 𝟙 (K.obj a.obj) ⟶ 𝟙 (K.obj a.obj) =>
      η.mat (e.hom.src v₀) (e.hom.src v₀))
        ((IsZero.iff_id_eq_zero _).1 (h0.of_iso (K.mapId _).symm))
    simp [id_mat] at h1
  obtain ⟨v⟩ := hne g hg
  obtain ⟨u, hu⟩ := (bijective_of_equivalence K.ι).2.2 ((K.map g).src v)
  rw [← hdeg, ← huniq ((K.map g).tgt v), (K.map g).deg_tgt, ← hu, K.ι.hom.deg_tgt]
  rfl

end FarTopology.Fusion.Detection

end
