import Canon.Lyubashenko.SphereLink
import Canon.Knot.IntFramed.Sanity
import Canon.Knot.SelfLinking.Sanity
import Canon.Lemmas.FurtherTheory.SphereLinkValue.Clasp
import Canon.Lemmas.FurtherTheory.SphereLinkValue.CutOpening
import Canon.Lemmas.FurtherTheory.SphereLinkValue.PointedNumbers
import Canon.Lemmas.FurtherTheory.SphereLinkValue.ValueIndependence
import Canon.Lemmas.Lyubashenko.TrivialBraidingValue
import Canon.Lemmas.FurtherNotions.ChainLink.Graded
import Canon.Lemmas.TensorCat.VecG.CoendPairing
import Canon.Lyubashenko.CTangle.Sanity
import Canon.Lyubashenko.LinkNumber.Sanity
import Canon.Lemmas.Lyubashenko.GradedOperatorsThree

/-!
# Tests for the number of a framed link of the 3-sphere

Every framed link of space presents one framed link of the sphere, up to isotopy, numbering and
orientation, and every framed link of the sphere is presented; the plane circle whose field turns
`k` times presents the unknot with framing `-k` and not with another one.

At an element fixed by the antipode the values are the link invariants `τ` of the presenting links
of space, and a link of the sphere has one and only one value, whatever presents it, wherever it is
cut and whatever induced morphism is taken. In every ribbon category the unknot with the framing `l`
has the value `ε θ_F ^ l Λ`, two circles side by side have the value `(ε Λ) ^ 2` and two circles
that link once the Hopf pairing of `Λ` with itself; a row of circles with `a₀, …, a_m` twists, of
which each links the next one, has the value `ε (T ^ a_m S ⋯ T ^ a₀ S 1)`. Scaling `Λ` by `c` scales
the values of a link with `n` components by `c ^ n`, and at `Λ = 0` a link with a component has the
value `0` only.

In vector spaces graded by a finite abelian group, where the coend has the basis `e_g`, the unknot
with the framing `l` has at `∑ a_g e_g` the value `∑ a_g θ_g ^ l` only. In super vector spaces this
is `(-1) ^ l` at the odd basis vector. In the modular category of `ℤ/3` over `ℤ/7` it is `3` for the
framing `0` and a Gauss sum, `5` or `2`, for the framings `1` and `-1`; there the Hopf link has the
value `3` and the link of two circles side by side the value `3 ^ 2 = 2`. A row of linked circles
has at the integral the sum over all ways to colour the circles by degrees. With trivial braiding, a
link with `n` components has the value `(∑ a_g) ^ n` only.
-/

noncomputable section

open scoped Manifold
open Metric CategoryTheory MonoidalCategory

namespace Lyubashenko.SphereLinkTest

open Knot TangleB

/-- The linear identification of triples with Euclidean space. -/
theorem euclidOfTriple_apply (q : ℝ × ℝ × ℝ) :
    tripleOfEuclid.symm q = !₂[q.1, q.2.1, q.2.2] :=
  tripleOfEuclid.injective (by rw [ContinuousLinearEquiv.apply_symm_apply, tripleOfEuclid_vec])

/-- A framed link read through a linear equivalence of the ambient spaces. -/
def transport {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {n : ℕ} (K : Knot.FramedLink F n) (e : F ≃L[ℝ] G) : Knot.FramedLink G n :=
  Knot.FramedLink.withFraming
    (K.toLink.map e e.contDiff.contMDiff e.injective fun x => by
      rw [mfderiv_eq_fderiv, e.fderiv]
      exact e.injective)
    (fun i t => e (K.framing i t)) (fun i => e.contDiff.comp (K.contDiff_framing i))
    (fun i t => congrArg e (K.periodic_framing i t)) fun i t c hc => by
      have h : HasDerivAt (fun s => e (K.toFun i s)) (e (deriv (K.toFun i) t)) t :=
        e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          ((K.toLink.contDiff i).differentiable (by simp) t).hasDerivAt
      refine K.not_tangent i t c (e.injective ?_)
      rw [map_smul, ← h.deriv]
      exact hc

variable {n : ℕ}

/-- Every framed link of space presents a framed link of the sphere. -/
theorem exists_presentsSphereLink (K : Knot.FramedLink (ℝ × ℝ × ℝ) n) :
    ∃ L, K.PresentsSphereLink L := by
  let K' := transport K tripleOfEuclid.symm
  have h := fun i : Fin n =>
    Knot.FramedLink.SelfLinkingSanity.existsUnique_isSelfLinkingNumber (K'.component i)
  choose f hf _ using fun i => h i
  exact ⟨_, K', f, fun i t => euclidOfTriple_apply _, fun i t => euclidOfTriple_apply _, hf,
    Knot.IntFramedLink.Sanity.isotopic_refl _⟩

/-- Presentation does not see isotopy, numbering or orientation of the presented link. -/
theorem presentsSphereLink_of_isotopicB {K : Knot.FramedLink (ℝ × ℝ × ℝ) n}
    {L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : K.PresentsSphereLink L) (h' : L.IsotopicB L') : K.PresentsSphereLink L' := by
  obtain ⟨K', f, h1, h2, h3, h4⟩ := h
  exact ⟨K', f, h1, h2, h3, Knot.IntFramedLink.Sanity.isotopic_trans h4 h'⟩

/-- A framed link of space presents only one framed link of the sphere, up to isotopy, numbering and
orientation. -/
theorem isotopicB_of_presentsSphereLink {K : Knot.FramedLink (ℝ × ℝ × ℝ) n}
    {L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : K.PresentsSphereLink L) (h' : K.PresentsSphereLink L') : L.IsotopicB L' := by
  obtain ⟨J, f, h1, h2, h3, h4⟩ := h
  obtain ⟨J', f', h1', h2', h3', h4'⟩ := h'
  obtain rfl : J = J' := Knot.FramedLink.ext' (fun i t => (h1 i t).trans (h1' i t).symm)
    fun i t => (h2 i t).trans (h2' i t).symm
  obtain rfl : f = f' := funext fun i =>
    Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique (h3 i) (h3' i)
  exact Knot.IntFramedLink.Sanity.isotopic_trans (Knot.IntFramedLink.Sanity.isotopic_symm h4) h4'

/-- Every framed link of the sphere is presented by a framed link of space. -/
theorem exists_framedLink_presentsSphereLink
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ K : Knot.FramedLink (ℝ × ℝ × ℝ) n, K.PresentsSphereLink L :=
  let ⟨K, _, hK, _⟩ := FurtherTheory.exists_presentsSphereLink_isCutTangle L
  ⟨K, hK⟩

/-- The plane circle whose field turns `k` times presents the unknot with framing `-k`, and with
no other framing. -/
theorem presentsSphereLink_twistedCircle (k : ℤ) :
    ∃ K : Knot.FramedLink (ℝ × ℝ × ℝ) 1,
      (∀ t, K.toFun 0 t = (Real.cos t, Real.sin t, 0)) ∧
      (∀ t, K.framing 0 t = (Real.cos (k * t) * Real.cos t, Real.cos (k * t) * Real.sin t,
        Real.sin (k * t))) ∧
      ∀ l : ℤ, K.PresentsSphereLink ⟨Knot.unknot.toSphere, fun _ => l⟩ ↔ l = -k := by
  obtain ⟨K₀, hK, hv, hz⟩ :=
    Knot.FramedLink.SelfLinkingSanity.exists_unknot_twisted_isSelfLinkingNumber k
  have h0 : ∀ t, K₀.toFun 0 t = !₂[Real.cos t, Real.sin t, 0] := fun t => by
    show K₀.toLink.toFun 0 t = _
    rw [hK]; rfl
  refine ⟨transport K₀ tripleOfEuclid, fun t => ?_, fun t => ?_, fun l => ⟨?_, ?_⟩⟩
  · show tripleOfEuclid (K₀.toFun 0 t) = _
    rw [h0, tripleOfEuclid_vec]
  · show tripleOfEuclid (K₀.framing 0 t) = _
    rw [hv, tripleOfEuclid_vec]
  · rintro ⟨K', f, h1, h2, h3, e, ε, -, hf⟩
    have hK' : K' = K₀ := by
      refine Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_
      · rw [h1, ← euclidOfTriple_apply]
        exact tripleOfEuclid.symm_apply_apply _
      · rw [h2, ← euclidOfTriple_apply]
        exact tripleOfEuclid.symm_apply_apply _
    have hl : l = f (e 0) := hf 0
    have h4 := h3 0
    rw [hK', Knot.FramedLink.component_zero] at h4
    rw [hl, Subsingleton.elim (e 0) 0]
    exact Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique h4 hz
  · rintro rfl
    refine ⟨K₀, fun _ => -k, fun i t => ?_, fun i t => ?_, fun i => ?_, ?_⟩
    · rw [← euclidOfTriple_apply]
      exact (tripleOfEuclid.symm_apply_apply _).symm
    · rw [← euclidOfTriple_apply]
      exact (tripleOfEuclid.symm_apply_apply _).symm
    · rw [Subsingleton.elim i 0, Knot.FramedLink.component_zero]
      exact hz
    · rw [hK]
      exact Knot.IntFramedLink.Sanity.isotopic_refl _

/-- The plane circle whose field turns once does not present the unknot with framing `1`. -/
theorem not_presentsSphereLink_twistedCircle_one :
    ∀ K : Knot.FramedLink (ℝ × ℝ × ℝ) 1,
      (∀ t, K.toFun 0 t = (Real.cos t, Real.sin t, 0)) →
      (∀ t, K.framing 0 t = (Real.cos t * Real.cos t, Real.cos t * Real.sin t, Real.sin t)) →
      ¬ K.PresentsSphereLink ⟨Knot.unknot.toSphere, fun _ => 1⟩ := by
  intro K hc hv h
  obtain ⟨K₁, hc₁, hv₁, h₁⟩ := presentsSphereLink_twistedCircle 1
  have e : K = K₁ := by
    refine Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_
    · rw [Subsingleton.elim i 0, hc, hc₁]
    · rw [Subsingleton.elim i 0, hv, hv₁]; simp
  rw [e, h₁] at h
  omega

universe w v u

section Zero

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- At `Λ = 0` a link with a component has no value but `0`. -/
theorem eq_zero_of_isSphereLinkValue_zero (hθ : TensorCat.IsRibbon θ) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)} {t : k}
    (h : IsSphereLinkValue k hθ hF 0 L t) : t = 0 := by
  obtain ⟨K, -, f, hf, Φ, hΦ, e⟩ := h
  by_contra ht
  refine h1 ((smul_right_injective _ ht) (e.symm.trans ?_))
  dsimp only; rw [smul_zero]
  apply (𝟭 C).map_injective
  rw [linkNumber, Functor.map_preimage, Functor.map_zero]
  simp [powPoint, BraidRep.tensorPow]

/-- The value does not see isotopy, numbering or orientation of the link. -/
theorem isSphereLinkValue_of_isotopicB (hθ : TensorCat.IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
    {L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {t : k}
    (h : IsSphereLinkValue k hθ hF Λ L t) (h' : L.IsotopicB L') :
    IsSphereLinkValue k hθ hF Λ L' t :=
  let ⟨K, hK, hf⟩ := h
  ⟨K, presentsSphereLink_of_isotopicB hK h', hf⟩

/-- In every ribbon category the unknot with the framing `l` has at `Λ` the value of the counit at
the image of `Λ` under the power `l` of the twist of the coend. -/
theorem isSphereLinkValue_unknot {θ : Aut (𝟭 C)} (hθ : TensorCat.IsRibbon θ) (l : ℤ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) {T : Aut F}
    (hT : TensorCat.IsCoendTwist θ hF T.hom) {t : k} (ht : Λ ≫ (T ^ l).hom ≫ e = t • 𝟙 (𝟙_ C)) :
    IsSphereLinkValue k hθ hF Λ ⟨Knot.unknot.toSphere, fun _ => l⟩ t := by
  obtain ⟨K, K', hK, h1, h2, h3, h4⟩ := FurtherTheory.exists_isCutTangle_turnedCap l
  obtain ⟨Φ, hΦ, -⟩ := hK.existsUnique_isInducedMorphism hθ hF
  refine ⟨K, ⟨K', fun _ => l, h1, h2, h3, Equiv.refl _, fun _ => false, ?_, fun _ => rfl⟩,
    _, hK, Φ, hΦ, ?_⟩
  · rw [Knot.Link.reorient_false]
    exact h4.toSphere
  · exact (FurtherTheory.linkNumber_eq_cutNumber hθ hF hK hΦ Λ).trans
      ((FurtherTheory.cutNumber_turnedCap hθ hF l (FurtherTheory.isCoendTwist_zpow hT l) he Λ).trans
        ht)

/-- Two circles that link once, the tangle of which is the clasp, have as value at `Λ`, in every
ribbon category, the Hopf pairing of `Λ` with itself. -/
theorem exists_isSphereLinkValue_clasp :
    ∃ (K : Knot.FramedLink (ℝ × ℝ × ℝ) 2)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
      K.PresentsSphereLink L ∧ IsCutTangle FurtherTheory.clasp K ∧
      ∀ (hθ : TensorCat.IsRibbon θ) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C}
        (hω : TensorCat.IsLeftCoendPairing F i ω) (Λ : 𝟙_ C ⟶ F) (t : k),
        (λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ Λ) ≫ ω = t • 𝟙 (𝟙_ C) →
          IsSphereLinkValue k hθ hω.1 Λ L t := by
  obtain ⟨K, hK⟩ := FurtherTheory.exists_isCutTangle_clasp
  obtain ⟨L, hL⟩ := exists_presentsSphereLink K
  exact ⟨K, L, hL, hK, fun hθ F i ω hω Λ t ht => ⟨K, hL, _, hK, _,
    FurtherTheory.isInducedMorphism_clasp hθ hω hK,
    (FurtherTheory.linkNumber_clasp hθ hω hK Λ).trans ht⟩⟩

/-- Two circles side by side have as value at `Λ`, in every ribbon category, the square of the
counit of the coend at `Λ`. -/
theorem exists_isSphereLinkValue_cap_cap [MonoidalLinear k C] (hθ : TensorCat.IsRibbon θ) :
    ∃ (K : Knot.FramedLink (ℝ × ℝ × ℝ) 2)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
      K.PresentsSphereLink L ∧
      ∀ {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
        (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F) (e : F ⟶ 𝟙_ C) (t : k),
        (∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) → Λ ≫ e = t • 𝟙 (𝟙_ C) →
          IsSphereLinkValue k hθ hF Λ L (t ^ 2) := by
  obtain ⟨K, hK, hX⟩ := CTangleSanity.exists_cTangleMorphism_cap_cap hθ
  obtain ⟨L, hL⟩ := exists_presentsSphereLink K
  refine ⟨K, L, hL, fun {F i} hF Λ e t he ht => ?_⟩
  have hΦ : IsInducedMorphism hθ (𝟭 C) hF hK
      ((e ⊗ₘ ((ρ_ F).hom ≫ e)) ≫ (ρ_ (𝟙_ C)).hom) := by
    intro X
    rw [hX]
    have h : (i (X 0) ⊗ₘ (i (X 1) ⊗ₘ 𝟙 (𝟙_ C))) ≫ (e ⊗ₘ ((ρ_ F).hom ≫ e)) ≫ (ρ_ (𝟙_ C)).hom =
        ((ε_ (ᘁ(X 0) : C) (X 0)) ⊗ₘ
          ((ρ_ (X 1 ⊗ (ᘁ(X 1) : C))).hom ≫ ε_ (ᘁ(X 1) : C) (X 1))) ≫ (ρ_ (𝟙_ C)).hom := by
      rw [tensorHom_comp_tensorHom_assoc, he, tensorHom_id, rightUnitor_naturality_assoc, he]
    refine Eq.trans ?_ (h.trans (Category.comp_id _).symm)
    change (𝟙 _ ≫ (i (X 0) ⊗ₘ (𝟙 _ ≫ (i (X 1) ⊗ₘ 𝟙 (𝟙_ C))))) ≫ _ = _
    rw [Category.id_comp, Category.id_comp]
    rfl
  refine ⟨K, hL, _, hK, _, hΦ, ?_⟩
  have h : ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ 𝟙 (𝟙_ C))))) ≫
      (e ⊗ₘ ((ρ_ F).hom ≫ e)) ≫ (ρ_ (𝟙_ C)).hom = t ^ 2 • 𝟙 (𝟙_ C) := by
    have h1 : ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ F).hom ≫ e = t • 𝟙 (𝟙_ C) := by
      rw [tensorHom_id, Category.assoc, rightUnitor_naturality_assoc, ht]
      simp [unitors_inv_equal]
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, h1, ht, MonoidalCategory.tensorHom_def]
    simp [smul_smul, sq, unitors_inv_equal]
  have h' := LinkNumberSanity.map_linkNumber (𝟭 C) hθ hΦ Λ
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm.trans (h'.trans h)

/-- **The chain link**: `m + 1` circles in a row, each of which links the next one once, with the
tangle of caps that make `a₀, …, a_m` twists, have as value at `Λ`, in every ribbon category,
`ε (T ^ a_m S ⋯ T ^ a₁ S T ^ a₀ S 1)`. Here `S` is the S-transformation `S_-(Λ)` of the coend, `T`
its twist, `1` its unit and `ε` its counit. -/
theorem exists_isSphereLinkValue_chain {θ : Aut (𝟭 C)} (hθ : TensorCat.IsRibbon θ) (m : ℕ)
    (a : Fin (m + 1) → ℤ) :
    ∃ (K : Knot.FramedLink (ℝ × ℝ × ℝ) (m + 1))
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      K.PresentsSphereLink L ∧ IsCutTangle (ChainLink.chain m a) K ∧
      ∀ {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {e : F ⟶ 𝟙_ C} {Ω : F ⊗ F ≅ F ⊗ F}
        (hε : TensorCat.IsCoendCounit (𝟭 C) F i e)
        (hΩ : TensorCat.IsCoendMonodromy (𝟭 C) F i Ω.hom) {T : Aut F}
        (_ : TensorCat.IsCoendTwist θ hε.1 T.hom) (Λ : 𝟙_ C ⟶ F) (t : k),
        (List.ofFn a).foldl
            (fun v l => v ≫ TensorCat.sTransformMinus (𝟭 C) hε hΩ Λ ≫ (T ^ l).hom)
            (TensorCat.coendUnit (𝟭 C) i) ≫ e = t • 𝟙 (𝟙_ C) →
          IsSphereLinkValue k hθ hε.1 Λ L t := by
  obtain ⟨K, hK⟩ := ChainLink.exists_isCutTangle_chain m a
  obtain ⟨L, hL⟩ := exists_presentsSphereLink K
  refine ⟨K, L, hL, hK, fun hε hΩ T hT Λ t ht => ?_⟩
  obtain ⟨Φ, hΦ, -⟩ := hK.existsUnique_isInducedMorphism hθ hε.1
  exact ⟨K, hL, _, hK, Φ, hΦ, (FurtherTheory.linkNumber_eq_cutNumber hθ hε.1 hK hΦ Λ).trans
    ((ChainLink.cutNumber_chain hθ hε hΩ hT Λ m a).trans ht)⟩

omit [RigidCategory C] [BraidedCategory C] in
/-- The power of a multiple of a point. -/
theorem powPoint_smul [MonoidalLinear k C] {F : C} (Λ : 𝟙_ C ⟶ F) (c : k) :
    ∀ m, powPoint (c • Λ) m = c ^ m • powPoint Λ m
  | 0 => by rw [pow_zero, one_smul]; rfl
  | m + 1 => by
    rw [powPoint, powPoint, powPoint_smul Λ c m, MonoidalCategory.tensorHom_def,
      MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    erw [Linear.comp_smul, Linear.comp_smul]
    rw [smul_smul, ← pow_succ']

/-- Scaling `Λ` by `c` scales a value of a link with `n` components by `c ^ n`. -/
theorem isSphereLinkValue_smul [MonoidalLinear k C] (hθ : TensorCat.IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {t : k}
    (h : IsSphereLinkValue k hθ hF Λ L t) (c : k) :
    IsSphereLinkValue k hθ hF (c • Λ) L (c ^ n * t) := by
  obtain ⟨K, hK, f, hf, Φ, hΦ, e⟩ := h
  refine ⟨K, hK, f, hf, Φ, hΦ, ?_⟩
  apply (𝟭 C).map_injective
  have e' := congrArg (fun φ : 𝟙_ C ⟶ 𝟙_ C => (𝟭 C).map φ) e
  rw [linkNumber, Functor.map_preimage] at e'
  rw [linkNumber, Functor.map_preimage, powPoint_smul]
  simp only [Linear.smul_comp, Linear.comp_smul]
  rw [e']
  simp [smul_smul]

/-- At an element fixed by the antipode the values of a link of the sphere are the invariants
`τ(K, Λ)` of the framed links `K` of space that present it. -/
theorem isSphereLinkValue_iff_isLinkInvariant (hθ : TensorCat.IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {γ : F ⟶ F}
    (hγ : TensorCat.IsDualCoendAntipode (𝟭 C) F i γ) {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≫ γ = Λ)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {t : k} :
    IsSphereLinkValue k hθ hF Λ L t ↔
      ∃ K : Knot.FramedLink (ℝ × ℝ × ℝ) n, K.PresentsSphereLink L ∧
        IsLinkInvariant hθ (𝟭 C) hF hγ hΛ K (t • 𝟙 (𝟙_ C)) :=
  Iff.rfl

/-- The choices of the cut and of the induced morphism are harmless: when the endomorphisms of the
unit are scalars, a link `K` of space that presents `L` gives one value of `L`, the same for all
cuts of all links that are isotopic to `K` up to the order of the components, and for every morphism
that a cut induces. -/
theorem exists_isSphereLinkValue_of_isCutTangle (hθ : TensorCat.IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    (hend : ∀ φ : 𝟙_ C ⟶ 𝟙_ C, ∃ t : k, φ = t • 𝟙 (𝟙_ C))
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K : Knot.FramedLink (ℝ × ℝ × ℝ) n} (hK : K.PresentsSphereLink L)
    {f : TangleB.FT.of (cutWord n) ⟶ TangleB.FT.of []} (hf : IsCutTangle f K) :
    ∃ t : k, IsSphereLinkValue k hθ hF Λ L t ∧
      ∀ {K' : Knot.FramedLink (ℝ × ℝ × ℝ) n} {f' : TangleB.FT.of (cutWord n) ⟶ TangleB.FT.of []}
        (hf' : IsCutTangle f' K'), K.Equivalent K' → ∀ (Φ : BraidRep.tensorPow F n ⟶ 𝟙_ C)
        (hΦ : IsInducedMorphism hθ (𝟭 C) hF hf' Φ),
          linkNumber hθ (𝟭 C) hΦ Λ = t • 𝟙 (𝟙_ C) := by
  obtain ⟨Φ, hΦ, -⟩ := hf.existsUnique_isInducedMorphism hθ hF
  obtain ⟨t, ht⟩ := hend (linkNumber hθ (𝟭 C) hΦ Λ)
  exact ⟨t, ⟨K, hK, f, hf, Φ, hΦ, ht⟩, fun hf' e Φ' hΦ' =>
    (FurtherTheory.linkNumber_eq_of_equivalent hθ hF hf hf' e hΦ hΦ' Λ).symm.trans ht⟩

/-- At an element fixed by the antipode a link of the sphere has at most one value. -/
theorem smul_eq_of_isSphereLinkValue (hθ : TensorCat.IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {γ : F ⟶ F}
    (hγ : TensorCat.IsDualCoendAntipode (𝟭 C) F i γ) {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≫ γ = Λ)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {t t' : k}
    (h : IsSphereLinkValue k hθ hγ.1 Λ L t) (h' : IsSphereLinkValue k hθ hγ.1 Λ L t') :
    t • 𝟙 (𝟙_ C) = t' • 𝟙 (𝟙_ C) := by
  obtain ⟨K, hK, f, hf, Φ, hΦ, e⟩ := h
  obtain ⟨K', hK', f', hf', Φ', hΦ', e'⟩ := h'
  exact e.symm.trans ((FurtherTheory.linkNumber_eq_of_presentsSphereLink hθ hγ hΛ hK hK' hf hf' hΦ
    hΦ').trans e')

/-- **The number `τ(L, Λ)` is an invariant of the framed links of the sphere**: when `Λ` is fixed by
the antipode and the endomorphisms of the unit object are the scalars, every framed link has one and
only one value, whatever presents it and wherever it is cut. -/
theorem existsUnique_isSphereLinkValue (hθ : TensorCat.IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {γ : F ⟶ F}
    (hγ : TensorCat.IsDualCoendAntipode (𝟭 C) F i γ) {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≫ γ = Λ)
    (hend : ∀ φ : 𝟙_ C ⟶ 𝟙_ C, ∃! t : k, φ = t • 𝟙 (𝟙_ C))
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃! t : k, IsSphereLinkValue k hθ hγ.1 Λ L t := by
  obtain ⟨K, f, hK, hf⟩ := FurtherTheory.exists_presentsSphereLink_isCutTangle L
  obtain ⟨Φ, hΦ, -⟩ := hf.existsUnique_isInducedMorphism hθ hγ.1
  obtain ⟨t, ht, hu⟩ := hend (linkNumber hθ (𝟭 C) hΦ Λ)
  have h : IsSphereLinkValue k hθ hγ.1 Λ L t := ⟨K, hK, f, hf, Φ, hΦ, ht⟩
  exact ⟨t, h, fun t' h' => hu t' (ht.trans (smul_eq_of_isSphereLinkValue k hθ hγ hΛ h h'))⟩

end Zero

section Vect

open CategoryTheory.RibbonCoendSanity TensorCat.DualCoendMulSanity ModifiedTrace

attribute [local instance] TiedVect.rigidV TiedVect.dualUnit

/-- In finite-dimensional complex vector spaces, whose coend is the unit object, the unknot has the
value `t` at the scalar `t`, whatever its framing. -/
theorem isSphereLinkValue_unknot_vect (l : ℤ) (t : ℂ) :
    IsSphereLinkValue ℂ (fgModuleCat_isRibbon_refl ℂ) isDualCoend_vect (t • 𝟙 (𝟙_ TiedVect.V))
      ⟨Knot.unknot.toSphere, fun _ => l⟩ t :=
  isSphereLinkValue_unknot ℂ (θ := (1 : Aut (𝟭 TiedVect.V))) (fgModuleCat_isRibbon_refl ℂ) l
    isDualCoend_vect _ (e := 𝟙 _) (fun _ => Category.comp_id _) (T := 1)
    (fun X => (Category.comp_id _).trans ((congrArg (· ≫ ε_ (ᘁX : TiedVect.V) X)
      (id_whiskerRight X (ᘁX : TiedVect.V))).trans (Category.id_comp _)).symm)
    (by rw [one_zpow]; exact (congrArg _ (Category.comp_id _)).trans (Category.comp_id _))

end Vect

section Braided

open TensorCat TensorCat.VecG Lyubashenko.Graded groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  (ζ : mulAbelianCocycles₃ G kˣ) (h1 : ∀ a b c, (toCocycle ζ).1 a b c = 1) {a : G → k}
  (ha : ∀ g, a g⁻¹ = a g)

include h1 ha

/-- In vector spaces graded by a finite abelian group, with a braiding that need not be symmetric,
every framed link has one and only one value at `∑ a_g e_g` if `a_g` is `a_(g⁻¹)`. -/
theorem existsUnique_isSphereLinkValue_braided
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃! t : k, IsSphereLinkValue k (isRibbon_twist ζ) isDualCoend_coendObj (weighted ζ a) L t := by
  obtain ⟨γ, hγ, hw⟩ := FurtherTheory.exists_antipode_weighted ζ h1
  refine existsUnique_isSphereLinkValue k (isRibbon_twist ζ) hγ
    ((hw a).trans (congrArg _ (funext ha))) (fun φ => ?_) L
  refine ⟨mat φ PUnit.unit PUnit.unit, ?_, ?_⟩
  · apply hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_smul_apply, mat_id_apply_self, mul_one]
  · rintro t rfl
    rw [mat_smul_apply, mat_id_apply_self, mul_one]

/-- There the unknot with the framing `l` has only the value `∑ a_g θ_g ^ l`, where `θ_g` is the
twist in the degree `g`. -/
theorem isSphereLinkValue_unknot_braided (l : ℤ) (t : k) :
    IsSphereLinkValue k (isRibbon_twist ζ) isDualCoend_coendObj (weighted ζ a)
      ⟨Knot.unknot.toSphere, fun _ => l⟩ t ↔ t = ∑ g, a g * (ζ.1.2 g g ^ l : kˣ) := by
  have h := isSphereLinkValue_unknot k (θ := VecG.twist ζ) (isRibbon_twist ζ) l isDualCoend_coendObj
    (weighted ζ a) (coendι_comp_coendCounit ζ h1) (T := FurtherTheory.gradedTwist ζ)
    (fun X => coendι_comp_coendTwist ζ X) (t := ∑ g, a g * (ζ.1.2 g g ^ l : kˣ)) (by
      rw [← Category.assoc, FurtherTheory.weighted_comp_gradedTwist_zpow,
        FurtherTheory.weighted_comp_coendCounit])
  exact ⟨fun h' => (existsUnique_isSphereLinkValue_braided ζ h1 ha _).unique h' h, fun e => e ▸ h⟩

omit ha in
/-- There the chain link with `l₀, …, l_m` twists has at the integral `r ∑ e_g` only the value
`∑ ∏ r θ_(g_j) ^ l_j ∏ w (g_j, g_(j + 1))`, the sum over all ways to colour the circles by degrees,
where `w` is the pairing of the coend. -/
theorem exists_isSphereLinkValue_chain_braided (r : k) (m : ℕ) (l : Fin (m + 1) → ℤ) :
    ∃ (K : Knot.FramedLink (ℝ × ℝ × ℝ) (m + 1))
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      K.PresentsSphereLink L ∧ IsCutTangle (ChainLink.chain m l) K ∧
      ∀ t, IsSphereLinkValue k (isRibbon_twist ζ) isDualCoend_coendObj (weighted ζ fun _ => r) L t ↔
        t = ∑ g : Fin (m + 1) → G, (∏ j, r * (ζ.1.2 (g j) (g j) ^ l j : kˣ)) *
          ∏ j : Fin m, (pairingScalar ζ (g j.castSucc) (g j.succ) : k) := by
  obtain ⟨K, hK⟩ := ChainLink.exists_isCutTangle_chain m l
  obtain ⟨L, hL⟩ := exists_presentsSphereLink K
  obtain ⟨Φ, hΦ, -⟩ := hK.existsUnique_isInducedMorphism (isRibbon_twist ζ) isDualCoend_coendObj
  have h := (FurtherTheory.linkNumber_eq_cutNumber (isRibbon_twist ζ) isDualCoend_coendObj hK hΦ
    (weighted ζ fun _ => r)).trans (ChainLink.cutNumber_chain_graded h1 r m l)
  exact ⟨K, L, hL, hK, fun t => ⟨fun h' => (existsUnique_isSphereLinkValue_braided ζ h1
    (a := fun _ => r) (fun _ => rfl) _).unique h' ⟨K, hL, _, hK, Φ, hΦ, h⟩,
      fun e => e ▸ ⟨K, hL, _, hK, Φ, hΦ, h⟩⟩⟩

end Braided

section Examples

open TensorCat TensorCat.VecG Lyubashenko.Graded groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

attribute [local instance] Pointed.fact_prime_seven

/-- In super vector spaces over `ℚ` the unknot with the framing `l` has at the odd basis vector of
the coend only the value `(-1) ^ l`. -/
theorem isSphereLinkValue_unknot_sVec (l : ℤ) (t : ℚ) :
    IsSphereLinkValue ℚ (isRibbon_twist (sVecCocycle ℚ)) isDualCoend_coendObj
      (weighted (sVecCocycle ℚ) fun g => if g = Multiplicative.ofAdd 1 then 1 else 0)
      ⟨Knot.unknot.toSphere, fun _ => l⟩ t ↔ t = (-1) ^ l := by
  rw [isSphereLinkValue_unknot_braided (sVecCocycle ℚ) (fun _ _ _ => rfl) (by decide),
    Finset.sum_eq_single (Multiplicative.ofAdd 1) (fun g _ hg => by rw [if_neg hg, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, one_mul]
  have : (sVecCocycle ℚ).1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = -1 := by
    rfl
  simp [this]

/-- The integral `∑ e_g` of the modular category of `ℤ/3` over `ℤ/7`, whose braiding is not
symmetric, gives the unknots with the framings `0`, `1` and `-1` only the values `3`, the Gauss sum
`1 + 2 + 2 = 5`, and `1 + 4 + 4 = 2`. -/
theorem isSphereLinkValue_unknot_three (t : ZMod 7) :
    (IsSphereLinkValue (ZMod 7) (isRibbon_twist cyclicThree) isDualCoend_coendObj
      (weighted cyclicThree fun _ => 1) ⟨Knot.unknot.toSphere, fun _ => 0⟩ t ↔ t = 3) ∧
    (IsSphereLinkValue (ZMod 7) (isRibbon_twist cyclicThree) isDualCoend_coendObj
      (weighted cyclicThree fun _ => 1) ⟨Knot.unknot.toSphere, fun _ => 1⟩ t ↔ t = 5) ∧
    (IsSphereLinkValue (ZMod 7) (isRibbon_twist cyclicThree) isDualCoend_coendObj
      (weighted cyclicThree fun _ => 1) ⟨Knot.unknot.toSphere, fun _ => -1⟩ t ↔ t = 2) := by
  have h := fun l (s : ZMod 7) (hs : _ = s) => (isSphereLinkValue_unknot_braided cyclicThree
    cyclicThree_assoc (a := fun _ => 1) (fun _ => rfl) l t).trans (Eq.congr_right hs)
  exact ⟨h 0 3 (by decide), h 1 5 (by decide), h (-1) 2 (by decide)⟩

/-- There the Hopf link has only the value `∑ 2 ^ (g h) = 3` at the integral, while two circles side
by side have only the value `3 ^ 2 = 2`: the value sees how the components are linked. -/
theorem exists_isSphereLinkValue_clasp_three :
    ∃ L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, IsSphereLinkValue (ZMod 7) (isRibbon_twist cyclicThree) isDualCoend_coendObj
        (weighted cyclicThree fun _ => 1) L t ↔ t = 3) ∧
      (∀ t, IsSphereLinkValue (ZMod 7) (isRibbon_twist cyclicThree) isDualCoend_coendObj
        (weighted cyclicThree fun _ => 1) L' t ↔ t = 3 ^ 2) := by
  obtain ⟨K, L, -, -, h⟩ := exists_isSphereLinkValue_clasp (k := ZMod 7)
    (C := VecG (ZMod 7) (toCocycle cyclicThree)) (θ := twist cyclicThree)
  obtain ⟨K', L', -, h'⟩ := exists_isSphereLinkValue_cap_cap (k := ZMod 7)
    (isRibbon_twist cyclicThree)
  have iff : ∀ {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
      {s : ZMod 7}, IsSphereLinkValue (ZMod 7) (isRibbon_twist cyclicThree) isDualCoend_coendObj
        (weighted cyclicThree fun _ => 1) L s → ∀ t, IsSphereLinkValue (ZMod 7)
          (isRibbon_twist cyclicThree) isDualCoend_coendObj (weighted cyclicThree fun _ => 1) L t ↔
            t = s := fun h t =>
    ⟨fun h' => (existsUnique_isSphereLinkValue_braided cyclicThree cyclicThree_assoc
      (a := fun _ => 1) (fun _ => rfl) _).unique h' h, fun e => e ▸ h⟩
  refine ⟨L, L', iff (h _ ⟨isDualCoend_coendObj, tensorHom_coendι_comp_coendPairing cyclicThree⟩
    _ 3 ?_), iff (h' _ _ _ 3 (coendι_comp_coendCounit cyclicThree cyclicThree_assoc)
      ((FurtherTheory.weighted_comp_coendCounit cyclicThree _).trans (by congr 1)))⟩
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_smul_apply, mat_id_apply_self, mul_one]
  refine (mat_leftUnitor_inv_comp _ _ _ _).trans ?_
  rw [mat_comp_apply]
  have e : ∀ p : Multiplicative (ZMod 3) × Multiplicative (ZMod 3),
      mat (weighted cyclicThree (fun _ => (1 : ZMod 7)) ⊗ₘ
        weighted cyclicThree (fun _ => (1 : ZMod 7))) (PUnit.unit, PUnit.unit) p *
          mat (coendPairing cyclicThree) p PUnit.unit =
            (pairingScalar cyclicThree p.1 p.2 : ZMod 7) := fun p =>
    (congrArg (· * _) ((mat_tensorHom _ _ _ _).trans (one_mul (1 : ZMod 7)))).trans (one_mul _)
  refine (congrArg _ (Finset.sum_congr rfl fun p _ => e p)).trans ?_
  decide

/-- There three linked circles in a row without twists have only the value `3 * 3 = 2` at the
integral, and two with one twist each only the Gauss sum `15 = 1`. -/
theorem exists_isSphereLinkValue_chain_three :
    (∃ L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      ∀ t, IsSphereLinkValue (ZMod 7) (isRibbon_twist cyclicThree) isDualCoend_coendObj
        (weighted cyclicThree fun _ => 1) L t ↔ t = 2) ∧
    ∃ L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      ∀ t, IsSphereLinkValue (ZMod 7) (isRibbon_twist cyclicThree) isDualCoend_coendObj
        (weighted cyclicThree fun _ => 1) L t ↔ t = 1 := by
  obtain ⟨-, L, -, -, h⟩ := exists_isSphereLinkValue_chain_braided cyclicThree cyclicThree_assoc 1 2
    fun _ => 0
  obtain ⟨-, L', -, -, h'⟩ := exists_isSphereLinkValue_chain_braided cyclicThree cyclicThree_assoc 1
    1 fun _ => 1
  exact ⟨⟨L, fun t => (h t).trans (Eq.congr_right (by decide))⟩,
    L', fun t => (h' t).trans (Eq.congr_right (by decide))⟩

end Examples

section Graded

open TensorCat TensorCat.VecG groupCohomology TrivialBraiding

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The coend of graded vector spaces with trivial braiding. -/
abbrev gradedCoend (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] :
    TrivialVec ℚ G :=
  coendObj ℚ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G ℚˣ))

/-- In graded vector spaces with trivial braiding a link has at `∑ a_g e_g` one value at most,
whatever presents it and wherever it is cut. -/
theorem eq_pow_of_isSphereLinkValue_graded
    {hF : IsDualCoend (𝟭 (TrivialVec ℚ G)) (gradedCoend G) coendι}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {α : 𝟙_ (TrivialVec ℚ G) ⟶ gradedCoend G} {t : ℚ}
    (h : IsSphereLinkValue ℚ (isRibbon_twist (1 : mulAbelianCocycles₃ G ℚˣ)) hF α L t) :
    t = (∑ g : G, mat α PUnit.unit g) ^ n := by
  obtain ⟨K, -, f, hf, Φ, hΦ, e⟩ := h
  rw [TrivialBraiding.linkNumber_eq hΦ α] at e
  have e' := congrArg (fun φ : 𝟙_ (TrivialVec ℚ G) ⟶ 𝟙_ (TrivialVec ℚ G) =>
    mat φ PUnit.unit PUnit.unit) e
  simpa [mat_smul_apply, mat_id_apply_self] using e'.symm

/-- There every link with `n` components has the value `(∑ a_g) ^ n` and no other. -/
theorem isSphereLinkValue_graded_iff
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (α : 𝟙_ (TrivialVec ℚ G) ⟶ gradedCoend G) (t : ℚ) :
    IsSphereLinkValue ℚ (isRibbon_twist (1 : mulAbelianCocycles₃ G ℚˣ)) isDualCoend_coendObj α L t ↔
      t = (∑ g : G, mat α PUnit.unit g) ^ n := by
  refine ⟨eq_pow_of_isSphereLinkValue_graded, ?_⟩
  rintro rfl
  obtain ⟨K, f, hK, hf⟩ := FurtherTheory.exists_presentsSphereLink_isCutTangle L
  obtain ⟨Φ, hΦ, -⟩ := hf.existsUnique_isInducedMorphism
    (isRibbon_twist (1 : mulAbelianCocycles₃ G ℚˣ)) isDualCoend_coendObj
  exact ⟨K, hK, f, hf, Φ, hΦ, TrivialBraiding.linkNumber_eq hΦ α⟩

end Graded

section Line

open TensorCat TensorCat.Pointed LineCoend LinkNumberSanity

attribute [local instance] TensorCat.Pointed.rigidCategory

/-- In the category with one object the value at `c` of a link with `n` components is `c ^ n`. -/
theorem eq_pow_of_isSphereLinkValue_line
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {α : 𝟙_ Line ⟶ 𝟙_ Line} {t : ℚ}
    (h : IsSphereLinkValue ℚ isRibbon_line isDualCoend_line α L t) : t = scalar α ^ n := by
  obtain ⟨K, -, f, hf, Φ, hΦ, e⟩ := h
  have e' := congrArg scalar e
  rw [scalar_linkNumber_line hΦ α] at e'
  simpa using e'.symm

end Line

end Lyubashenko.SphereLinkTest

end
