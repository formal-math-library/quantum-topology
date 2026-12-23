/-
The charge and the structure of a glued field of a surgery cut along its new tori.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.GluedDegree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.GluedStructure
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SmoothAdapted
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The charge of a glued field

Let a glued field of a cut surgery be horizontal on the ends of the exterior piece, the punctured
new solid tori, and run backwards along their thin tori.  Then its charge is the
centre plus twice the class of the field of the exterior piece, read by linking numbers.  So,
when such a field is glued from fields of the other pieces of class zero, the structure of every
glued field is one translate, that of the surgery equation, plus the images of the classes of
its pieces: no shift is left free.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.IsGluedField.hasCharge`: the charge.
* `SeibergWitten.TorsionSide.TorusCut.Neck.eq_add_sum_fieldClass`: the structure.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Manifold AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder
open Canon (differential toSphereThree)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : TorusManifold} [CompactSpace M.carrier] [ConnectedSpace M.carrier]
  {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  {N : C.Neck d} {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M.carrier}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : Canon.SphereThree → M.carrier} {σ : Fin L.numComponents → ℝ × ℂ → M.carrier}

omit [ConnectedSpace M.carrier] in
/-- A field which runs backwards along thin new tori up to positive factors is a positive
multiple of one which runs so exactly on some tori. -/
private theorem exists_smul_eq (g : L.IsSurgeryGluing o τ ψ σ) {v : M.Field}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M.carrier)) (hv0 : ∀ x, v x ≠ 0)
    {e : Fin 3 → M.Field} (he : IsLocalFrameOn (𝓡 3) E3 ∞ e univ) {δ : ℝ} (hδ : 0 < δ)
    (hthin : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ δ → ∃ c : ℝ, 0 < c ∧ (v (σ i p) : E3) =
      c • (-Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0))) :
    ∃ φ : M.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ ∧ (∀ x, 0 < φ x) ∧ ∃ δ' : ℝ, 0 < δ' ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ δ' → φ (σ i p) • (v (σ i p) : E3) =
        -Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0) := by
  obtain ⟨T, hT, -, hTt⟩ := exists_smooth_adapted g he ⟨v, hv.continuous, hv0⟩
  -- the factor
  set cv : M.carrier → Fin 3 → ℝ := fun x => frameCoords he x (v x)
  set cT : M.carrier → Fin 3 → ℝ := fun x => frameCoords he x (T.toFun x)
  have hcv : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => cv x l := fun l x =>
    contMDiffAt_pi_space.1 (contMDiffAt_frameCoords he (hv x)) l
  have hcT : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => cT x l := fun l x =>
    contMDiffAt_pi_space.1 (contMDiffAt_frameCoords he (hT x)) l
  have hpos : ∀ x, 0 < ∑ l, cv x l * cv x l := fun x =>
    lt_of_le_of_ne (Finset.sum_nonneg fun l _ => mul_self_nonneg _) fun h0 => hv0 x
      ((frameCoords he x).map_eq_zero_iff.1 (funext fun l => mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg _).1 h0.symm l
          (Finset.mem_univ l))))
  set q : M.carrier → ℝ := fun x => (∑ l, cT x l * cv x l) / ∑ l, cv x l * cv x l
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ q :=
    (contMDiff_finsetSum (t := Finset.univ) fun l _ => (hcT l).mul (hcv l)).div₀
      (contMDiff_finsetSum (t := Finset.univ) fun l _ => (hcv l).mul (hcv l))
      fun x => (hpos x).ne'
  set δ' := min δ 1
  have hqt : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ δ' → 0 < q (σ i p) ∧ q (σ i p) • (v (σ i p) : E3) =
      -Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0) := fun i p hp => by
    obtain ⟨c, hc, hcp⟩ := hthin i p (hp.trans (min_le_left _ _))
    have hTv : (T.toFun (σ i p) : E3) = c⁻¹ • (v (σ i p) : E3) := by
      exact (hTt i p (hp.trans (min_le_right _ _))).trans ((inv_smul_smul₀ hc.ne' _).symm.trans
        (congrArg (fun y : E3 => c⁻¹ • y) hcp.symm))
    have hcT' : cT (σ i p) = c⁻¹ • cv (σ i p) :=
      (congrArg (frameCoords he (σ i p)) hTv).trans (map_smul _ _ _)
    have hqc : q (σ i p) = c⁻¹ := by
      show _ / _ = _
      rw [hcT']
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      exact mul_div_cancel_right₀ _ (hpos _).ne'
    refine ⟨hqc ▸ inv_pos.2 hc, ?_⟩
    rw [hqc]
    exact (congrArg (fun y : E3 => c⁻¹ • y) hcp).trans (inv_smul_smul₀ hc.ne' _)
  set S : Set M.carrier := ⋃ i, σ i '' (univ ×ˢ Metric.closedBall (0 : ℂ) δ')
  have hS : IsClosed S := (isCompact_iUnion fun i =>
    g.isTubeSystem_solid.isCompact_image i (isCompact_closedBall 0 δ')).isClosed
  have hdisj : Disjoint {x | q x ≤ 0} S := disjoint_left.2 fun x hx hxS => by
    obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hxS
    exact not_lt.2 hx (hqt i p (mem_closedBall_zero_iff.1 hp)).1
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    (isClosed_le hq.continuous continuous_const) hS hdisj
  refine ⟨fun x => (1 - χ x) + χ x * q x, (contMDiff_const.sub χ.contMDiff).add
    (χ.contMDiff.mul hq), fun x => ?_, δ', lt_min hδ one_pos, fun i p hp => ?_⟩
  · rcases le_or_gt (q x) 0 with hx | hx
    · simp [hχ0 hx]
    · rcases (hχ x).2.eq_or_lt with h1 | h1
      · simp [h1, hx]
      · nlinarith [(hχ x).1, mul_nonneg (hχ x).1 hx.le]
  · have hmem : σ i p ∈ S :=
      mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩
    simpa [hχ1 hmem] using (hqt i p hp).2

variable {a : ι} [ConnectedSpace (P a).carrier]
  (hp : IsExteriorPiece L o σ (d a).frame (C.incl a)) (g : L.IsSurgeryGluing o τ ψ σ)
  {r₀ : Fin L.numComponents → ℝ}
  (hE : IsTubeEnds σ (d a).isFrame (C.incl a) (d a).exhaustion
    (direction (d a).isFrame (d a).endField) r₀)
  {π : (P a).H →+ Fin L.numComponents → ℤ}
  (hπ : ∀ (δ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hl : ∀ i, Canon.AreDisjointLoops δ (L.curve i))
    (γ : C(stdSimplex ℝ (Fin 2), (P a).carrier)),
    (∀ s, C.incl a (γ s) = ψ (toSphereThree (δ (s.1 1)))) → ∀ i,
      π ((P a).classMap (cycleClass ℤ (singularChainComplexB ℤ (P a).carrier) 1
        (singularChainComplexB.ofSimplex ℤ 1 γ))) i = Canon.linkingNumber (hl i))

include hp g hE hπ

/-- **The charge of a glued field** which is horizontal on the ends of the exterior piece and runs
backwards along the thin tori about the new cores. -/
theorem IsGluedField.hasCharge {w : ∀ a, (P a).Field} {v : M.Field} (hv : N.IsGluedField w v)
    (h : C.IsMatched d r)
    (hhor : ∀ x, 0 < (d a).exhaustion x → ∀ X : TangentSpace (𝓡 3) x,
      differential (𝓡 3) (𝓡 3) (C.incl a) x X = (v (C.incl a x) : E3) →
        (d a).isFrame.coeff 2 x X = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hthin : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ δ → ∃ c : ℝ, 0 < c ∧ (v (σ i p) : E3) =
      c • (-Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0)))
    {m : (P a).H} (hm : (P a).IsCentre m) :
    L.HasCharge o τ ψ σ ⟨v, hv.contMDiff.continuous, hv.ne_zero⟩
      (π m + 2 • π ((d a).fieldClass m (w a))) := by
  classical
  obtain ⟨φ, hφ, hφ0, δ', hδ', hφt⟩ := exists_smul_eq g hv.contMDiff hv.ne_zero N.isFrame hδ hthin
  set e := d a
  -- the exact multiple, a glued field of the same tuple
  set G : M.Field := fun x => φ x • v x with hG
  have hGd : ∀ x, direction N.isFrame G x = direction N.isFrame v x := fun x =>
    direction_eq_of_coeff_eq_mul N.isFrame N.isFrame (hφ0 x) fun i => by
      show _ = _
      rw [hG, map_smul, smul_eq_mul]
  have hGv : N.IsGluedField w G :=
    ⟨hφ.smul_section hv.contMDiff, fun x => smul_ne_zero (hφ0 x).ne' (hv.ne_zero x),
      fun x hx => (hGd x).trans (hv.direction_seamRegion x hx),
      fun a z => (hGd _).trans (hv.direction_pushed a z), hv.isEndField, hv.direction_end⟩
  obtain ⟨u, hu, hu0, huG⟩ := hp.exists_pullback G hGv.contMDiff hGv.ne_zero
  have hhor' : ∀ x, 0 < e.exhaustion x → direction e.isFrame u x 2 = 0 := fun x hx => by
    set L := differential (𝓡 3) (𝓡 3) (C.incl a) x
    have hc := hφ0 (C.incl a x)
    have h2 : e.isFrame.coeff 2 x ((φ (C.incl a x))⁻¹ • u x) = 0 := hhor x hx _
      ((L.map_smul _ _).trans ((congrArg (fun y : E3 => (φ (C.incl a x))⁻¹ • y) (huG x)).trans
        (inv_smul_smul₀ hc.ne' _)))
    rw [map_smul, smul_eq_mul, mul_eq_zero] at h2
    show (Real.sqrt _)⁻¹ * e.isFrame.coeff 2 x (u x) = 0
    rw [h2.resolve_left (inv_ne_zero hc.ne'), mul_zero]
  obtain ⟨K, hK, hch, γ, hγ, hdeg⟩ := hE.exists_hasCharge_degree_of_extension hp g
    (P a).orientation e.orientation_eq hu hu0 le_rfl hhor'
    (G := ⟨G, hGv.contMDiff.continuous, hGv.ne_zero⟩) hδ' hu hu0 (fun x => (huG x).symm)
    (fun x _ => rfl) hhor' fun i p hp' => hφt i p hp'
  -- the class of the loops
  set z : Fin K.numComponents → integralH1 (P a).carrier := fun j => cycleClass ℤ
    (singularChainComplexB ℤ (P a).carrier) 1 (singularChainComplexB.ofSimplex ℤ 1 (γ j))
  have hz : L.locusCharge K hK = π ((P a).classMap (∑ j, z j)) :=
    locusCharge_eq_apply_sum (κ := π.comp (P a).classMap) hπ hK hγ (z := z) fun _ => rfl
  have hcls : (P a).classMap (∑ j, z j) = m + 2 • e.fieldClass m (w a) := by
    refine (b a).ext_elem fun j => ?_
    have h1 : ((b a).coord j ((P a).classMap (∑ j, z j)) : ℝ) =
        2 * e.degree u j := by
      rw [TorusManifold.Data.degree, hdeg (e.circleMap j) (e.contMDiff_circleMap j) _
        (e.isWindingHom_circleMap j), map_sum, map_sum, Int.cast_sum]
      rfl
    have h2 : ((b a).coord j ((P a).classMap (∑ j, z j)) : ℝ) =
        (b a).coord j (m + 2 • e.fieldClass m (w a)) := by
      rw [h1, hGv.degree_eq_of_pullback h a hu hu0 huG hhor' j, map_add, map_nsmul, Int.cast_add,
        nsmul_eq_mul, Int.cast_mul, hm.coord_fieldClass e (hv.isEndField a) j]
      push_cast
      ring
    simpa [Basis.coord_apply] using Int.cast_inj.1 h2
  rw [hz, hcls, map_add, map_nsmul] at hch
  obtain ⟨-, v', w', K', hK', ⟨q, hq⟩, hcf, hk⟩ := hch
  refine ⟨g, v', w', K', hK', ⟨q, Canon.AreHomotopicOn.trans ?_ hq⟩, hcf, hk⟩
  refine ⟨fun t x => (1 - (t : ℝ)) • v x.1 + (t : ℝ) • G x.1, ?_, fun t x => ?_,
    fun x => by simp, fun x => by simp⟩
  · exact continuous_tangent_smul_add_smul (hv.contMDiff.continuous.comp
      (continuous_subtype_val.comp continuous_snd))
      (hGv.contMDiff.continuous.comp (continuous_subtype_val.comp continuous_snd))
      (a := fun s : unitInterval × ({q}ᶜ : Set M.carrier) => 1 - (s.1 : ℝ))
      (b := fun s : unitInterval × ({q}ᶜ : Set M.carrier) => (s.1 : ℝ))
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
      (continuous_subtype_val.comp continuous_fst)
  · show (1 - (t : ℝ)) • v x.1 + (t : ℝ) • (φ x.1 • v x.1) ≠ 0
    rw [smul_smul, ← add_smul]
    refine smul_ne_zero ?_ (hv.ne_zero _)
    rcases t.2.2.eq_or_lt with h1 | h1
    · simp [h1, (hφ0 x.1).ne']
    · nlinarith [mul_nonneg t.2.1 (hφ0 x.1).le, t.2.1]

variable {A : Type*} [AddCommGroup A] {D : SmoothEulerStructure (𝓡 3) M.carrier → A}
  {μ : Fin L.numComponents → A}

/-- **The structure of the normalised field** from any field of known charge. -/
theorem IsGluedField.eq_add_sum_smul {w : ∀ a, (P a).Field} {v : M.Field}
    (hv : N.IsGluedField w v) (h : C.IsMatched d r)
    (hhor : ∀ x, 0 < (d a).exhaustion x → ∀ X : TangentSpace (𝓡 3) x,
      differential (𝓡 3) (𝓡 3) (C.incl a) x X = (v (C.incl a x) : E3) →
        (d a).isFrame.coeff 2 x X = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hthin : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ δ → ∃ c : ℝ, 0 < c ∧ (v (σ i p) : E3) =
      c • (-Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0)))
    {m : (P a).H} (hm : (P a).IsCentre m)
    (hcharge : ∀ (G₁ G₂ : Canon.NonsingularVectorField 3 M.carrier)
      (k₁ k₂ : Fin L.numComponents → ℤ),
      L.HasCharge o τ ψ σ G₁ k₁ → L.HasCharge o τ ψ σ G₂ k₂ →
        ∃ m : Fin L.numComponents → ℤ, (∀ j, k₁ j = k₂ j + 2 * m j) ∧
          D (SmoothEulerStructure.mk G₁.toFun (isRelativeVectorField_nonsingular G₁)) -
            D (SmoothEulerStructure.mk G₂.toFun (isRelativeVectorField_nonsingular G₂)) =
              ∑ j, m j • μ j)
    {G₀ : Canon.NonsingularVectorField 3 M.carrier} {k₀ d₀ : Fin L.numComponents → ℤ}
    (hG₀ : L.HasCharge o τ ψ σ G₀ k₀) (hd₀ : ∀ j, k₀ j = π m j + 2 * d₀ j) :
    D (SmoothEulerStructure.mk v hv.isRelative) =
      D (SmoothEulerStructure.mk G₀.toFun (isRelativeVectorField_nonsingular G₀)) -
        ∑ j, d₀ j • μ j + ∑ j, π ((d a).fieldClass m (w a)) j • μ j := by
  obtain ⟨k, hk, hD⟩ := hcharge _ _ _ _ (hv.hasCharge hp g hE hπ h hhor hδ hthin hm) hG₀
  have hk' : ∀ j, k j = π ((d a).fieldClass m (w a)) j - d₀ j := fun j => by
    have := hk j
    simp only [Pi.add_apply, two_nsmul, hd₀] at this
    linarith
  simp only [hk', sub_eq_add_neg, add_zsmul, neg_zsmul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at hD
  rw [← sub_eq_zero] at hD ⊢
  refine Eq.trans ?_ hD
  abel

omit [ConnectedSpace (P a).carrier] in
/-- **The structure of every glued field.**  When one field tangent to the tori which runs
backwards along the thin ones is glued from fields of the other pieces of class zero, the
structure of a glued field is the translate `D G₀ - ∑ d₀ • μ` plus the images of the classes. -/
theorem eq_add_sum_fieldClass [Fintype ι] [∀ c, ConnectedSpace (P c).carrier]
    {J : integralH1 M.carrier →+ A} {m : ∀ c, (P c).H} (hm : ∀ c, (P c).IsCentre (m c))
    {inclA : ∀ c, (P c).H →+ A}
    (hincl : ∀ c x, inclA c ((P c).classMap x) = J (integralH1.map (C.incl c) x))
    {k : ℕ} {bM : Basis (Fin k) ℤ M.H} (dM : M.Data bM) {proj : A →+ M.H}
    (hproj : ∀ x, proj (J x) = M.classMap x)
    (hrange : ∀ {Y : Type} [TopologicalSpace Y] (f : C(Y, M.carrier)),
      Topology.IsOpenEmbedding f → ∀ (K : Set M.carrier), IsClosed K → K ⊆ range f →
      ∀ (u u' : M.Field) (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
        (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
        (∀ q ∉ K, u q = u' q) → ∃ c, D (SmoothEulerStructure.mk u hu) -
          D (SmoothEulerStructure.mk u' hu') = J (integralH1.map f c))
    (hcharge : ∀ (G₁ G₂ : Canon.NonsingularVectorField 3 M.carrier)
      (k₁ k₂ : Fin L.numComponents → ℤ),
      L.HasCharge o τ ψ σ G₁ k₁ → L.HasCharge o τ ψ σ G₂ k₂ →
        ∃ m : Fin L.numComponents → ℤ, (∀ j, k₁ j = k₂ j + 2 * m j) ∧
          D (SmoothEulerStructure.mk G₁.toFun (isRelativeVectorField_nonsingular G₁)) -
            D (SmoothEulerStructure.mk G₂.toFun (isRelativeVectorField_nonsingular G₂)) =
              ∑ j, m j • μ j)
    (hlocal : ∀ (W K : Set M.carrier), IsOpen W → IsClosed K → K ⊆ W →
      ∀ {a a' b b' : (q : M.carrier) → TangentSpace (𝓡 3) q}
        (ha : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a)
        (ha' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a')
        (hb : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
        (hb' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b'),
        (∀ q ∉ K, a q = a' q) → (∀ q ∉ K, b q = b' q) → EqOn a b W → EqOn a' b' W →
          D (SmoothEulerStructure.mk a ha) - D (SmoothEulerStructure.mk a' ha') =
            D (SmoothEulerStructure.mk b hb) - D (SmoothEulerStructure.mk b' hb'))
    (hπb : Bijective (π.comp (P a).classMap))
    (hμ : ∀ x, J (integralH1.map (C.incl a) x) = ∑ i, π ((P a).classMap x) i • μ i)
    (hinj : ∀ c, c ≠ a → ∀ y, TorusManifold.mapH (C.incl c) y = 0 → y = 0)
    (h : C.IsMatched d r) {ws : ∀ c, (P c).Field} {vs : M.Field} (hvs : N.IsGluedField ws vs)
    (hws : ∀ c, c ≠ a → (d c).fieldClass (m c) (ws c) = 0)
    (hhor : ∀ x, 0 < (d a).exhaustion x → ∀ X : TangentSpace (𝓡 3) x,
      differential (𝓡 3) (𝓡 3) (C.incl a) x X = (vs (C.incl a x) : E3) →
        (d a).isFrame.coeff 2 x X = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hthin : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ δ → ∃ c : ℝ, 0 < c ∧ (vs (σ i p) : E3) =
      c • (-Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0)))
    {G₀ : Canon.NonsingularVectorField 3 M.carrier} {k₀ d₀ : Fin L.numComponents → ℤ}
    (hG₀ : L.HasCharge o τ ψ σ G₀ k₀) (hd₀ : ∀ j, k₀ j = π (m a) j + 2 * d₀ j)
    {w : ∀ c, (P c).Field} {v : M.Field} (hv : N.IsGluedField w v) :
    D (SmoothEulerStructure.mk v hv.isRelative) =
      D (SmoothEulerStructure.mk G₀.toFun (isRelativeVectorField_nonsingular G₀)) -
        ∑ j, d₀ j • μ j + ∑ c, inclA c ((d c).fieldClass (m c) (w c)) := by
  classical
  have h1 := sub_eq_sum_fieldClass_sub (κ := π.comp (P a).classMap) hm hincl dM hproj hrange hp g
    hE hcharge hlocal hπb hπ hμ hinj h hv hvs
  have h2 := hvs.eq_add_sum_smul hp g hE hπ h hhor hδ hthin (hm a) hcharge hG₀ hd₀
  obtain ⟨x, hx⟩ := (P a).surjective_classMap ((d a).fieldClass (m a) (ws a))
  have h3 : ∑ c, inclA c ((d c).fieldClass (m c) (ws c)) =
      ∑ j, π ((d a).fieldClass (m a) (ws a)) j • μ j := by
    rw [Finset.sum_eq_single a (fun c _ hc => by rw [hws c hc, map_zero])
      (fun hn => absurd (Finset.mem_univ a) hn), ← hx, hincl, hμ]
  simp only [map_sub, Finset.sum_sub_distrib, h3] at h1
  rw [sub_eq_iff_eq_add.1 h1, h2]
  abel

end SeibergWitten.TorsionSide.TorusCut.Neck

end
