import Canon.Lemmas.Supplements.CobordismAction.FrameChanges
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BaseChangeStratum
import Canon.Lemmas.Supplements.CobordismAction.RegionMotion

/-!
# Pictures that move with the strand region

A motion of the strand region of a cell gives every point of space a position and a moved point.
The product of a bordism with a picture and of the relation of the motion consists of the pairs of
an old point and a point of space that moves to its image.  It has a picture again: the second entry
of the pair.  Its framing is the old one where the motion is the identity on the differences between
the picture and the framing, so the picture has to be upright over the points that move.

## Main definitions

* `Supplements.RegionMotion.IsAdapted`: the pictures that are upright over the core of a motion.
* `Supplements.RegionMotion.relationGraph`: the framing of the relation of a motion.
* `Supplements.RegionMotion.movedPicture`: the picture on the product.

## Main results

* `Supplements.RegionMotion.isFramedRegion`: the vectors of space frame the relation.
* `Supplements.RegionMotion.isPicture_movedPicture`: the moved picture is a picture.
-/

open scoped ContDiff Matrix Topology
open Bundle CobordismSingularities.Collar HigherBord HigherFusion

noncomputable section

namespace Supplements

/-- The path of matrices over a point that is moved with the derivative `L`, when `A` is the path
over the moved point. -/
def carriedPath (L : Matrix (Fin 3) (Fin 3) ℝ) (A : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)) :
    C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ) :=
  1 + (A - 1) * ContinuousMap.const _ L

section CarriedPath

variable {L : Matrix (Fin 3) (Fin 3) ℝ} {A : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)}

/-- The matrices of the carried path. -/
theorem carriedPath_apply (t : unitInterval) : carriedPath L A t = 1 + (A t - 1) * L := rfl

/-- The carried path depends continuously on the derivative and the path. -/
theorem continuous_carriedPath : Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ ×
    C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ) => carriedPath p.1 p.2 :=
  continuous_const.add ((continuous_snd.sub continuous_const).mul
    (ContinuousMap.continuous_const'.comp continuous_fst))

variable (h : ∀ t, L * (A t - 1) = A t - 1)
include h

/-- The carried path has the determinants of the path over the moved point. -/
theorem det_carriedPath (t : unitInterval) : (carriedPath L A t).det = (A t).det := by
  rw [carriedPath_apply, Matrix.det_one_add_mul_comm, h, add_sub_cancel]

/-- A vector whose image under the derivative is a value of the path over the moved point is the
value of the carried path at a vector over the same one. -/
theorem exists_carriedPath_mulVec {t : unitInterval} {c w : Fin 3 → ℝ} (hc : A t *ᵥ c = L *ᵥ w) :
    ∃ v, L *ᵥ v = c ∧ carriedPath L A t *ᵥ v = w := by
  have h₁ : L *ᵥ (w - (A t - 1) *ᵥ c) = c := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h, ← hc, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_sub_cancel]
  refine ⟨_, h₁, ?_⟩
  rw [carriedPath_apply, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec,
    sub_add_cancel]

end CarriedPath

/-- The derivatives of a smooth family of maps depend continuously on the time and the point. -/
theorem continuous_fderiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → V → W}
    (hf : ContDiff ℝ ∞ fun p : ℝ × V => f p.1 p.2) :
    Continuous fun p : ℝ × V => fderiv ℝ (f p.1) p.2 :=
  (ContDiff.fderiv (n := 0) (m := ∞) (f := fun p : ℝ × V => f p.1) (g := Prod.snd)
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)).continuous

namespace RegionMotion

variable {J : Cell} {a l : ℕ} (D : RegionMotion J a) {t : ℝ} {q : Fin 3 → ℝ}
  {P : Set (PicturePoint l)}

/-- Outside of the core the motion rests. -/
theorem fderiv_of_notMem (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∉ D.core) :
    fderiv ℝ (D.map t) q = ContinuousLinearMap.id ℝ _ ∧ fderiv ℝ (D.pos t) q = 0 := by
  have h := D.isClosed_core.isOpen_compl.mem_nhds hq
  exact ⟨((hasFDerivAt_id q).congr_of_eventuallyEq
      (Filter.eventually_of_mem h (D.map_of_notMem t ht))).fderiv,
    ((hasFDerivAt_const (D.pos t q) q).congr_of_eventuallyEq
      (Filter.eventually_of_mem h fun q' hq' => D.pos_of_notMem t ht q' hq' q hq)).fderiv⟩

/-- The derivative of the motion as a matrix. -/
def jacobian (t : ℝ) (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (D.map t) q : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)

/-- The matrix applied to a vector is the derivative. -/
theorem jacobian_mulVec (t : ℝ) (q ξ : Fin 3 → ℝ) :
    D.jacobian t q *ᵥ ξ = fderiv ℝ (D.map t) q ξ := by
  rw [jacobian, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

/-- The derivative depends continuously on the time and the point. -/
theorem continuous_jacobian : Continuous fun p : ℝ × (Fin 3 → ℝ) => D.jacobian p.1 p.2 :=
  continuous_matrix fun i _ =>
    (continuous_apply i).comp ((continuous_fderiv D.contDiff_map).clm_apply continuous_const)

/-- The picture is adapted to the motion: over the core its first two coordinates are those of the
framing, and over the beads there its derivative is the framing. -/
structure IsAdapted (P : Set (PicturePoint l)) : Prop where
  core : ∀ z ∈ P, z.2.1 ∈ D.core → ∀ r, ∀ i ≠ 2, z.2.2 r i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i
  beads : ∀ z ∈ P, z.2.1 ∈ D.core → z.2.1 ∈ D.beads → z.2.2 = 1

variable {D}

/-- The motion does not see the difference between an adapted picture and the framing. -/
theorem IsAdapted.fderiv_eq (h : D.IsAdapted P) {z : PicturePoint l} (hz : z ∈ P)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : D.map t q = z.2.1) (r : unitInterval) (w : Fin 3 → ℝ) :
    fderiv ℝ (D.pos t) q ((z.2.2 r - 1) *ᵥ w) = 0 ∧
      fderiv ℝ (D.map t) q ((z.2.2 r - 1) *ᵥ w) = (z.2.2 r - 1) *ᵥ w := by
  by_cases hC : z.2.1 ∈ D.core
  · by_cases hB : z.2.1 ∈ D.beads
    · rw [h.beads z hz hC hB]
      simp
    · have hw : (z.2.2 r - 1) *ᵥ w = ((z.2.2 r - 1) *ᵥ w) 2 • Pi.single 2 1 := by
        ext i
        by_cases hi : i = 2
        · subst hi
          simp
        · have : (z.2.2 r *ᵥ w) i = ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w) i :=
            congrArg (· ⬝ᵥ w) (h.core z hz hC r i hi)
          rw [Matrix.sub_mulVec, Pi.sub_apply, this, sub_self]
          simp [hi]
      rw [hw, map_smul, map_smul, D.fderiv_pos t ht q (hq ▸ hB), D.fderiv_map t ht q (hq ▸ hB),
        smul_zero]
      exact ⟨rfl, rfl⟩
  · obtain ⟨h₁, h₂⟩ := D.fderiv_of_notMem ht (fun hq' => hC (hq ▸ D.map_mem t ht q hq'))
    rw [h₁, h₂]
    exact ⟨rfl, rfl⟩

/-- The matrix of the motion fixes the difference between an adapted picture and the framing. -/
theorem IsAdapted.jacobian_mul (h : D.IsAdapted P) {z : PicturePoint l} (hz : z ∈ P)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : D.map t q = z.2.1) (r : unitInterval) :
    D.jacobian t q * (z.2.2 r - 1) = z.2.2 r - 1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, jacobian_mulVec]
  exact (h.fderiv_eq hz ht hq r w).2

variable (D) (τ : (Fin (l + 1) → ℝ) → ℝ)

/-- The graph of the framing of the relation of a motion by the vectors of space: at the point `q`
the vector `ξ` frames its image under the derivatives of the position and of the moved point. -/
def relationGraph : Set (FramedGraph l) :=
  {w | ∃ q, w.1.1.1 = extendZero a (D.pos (τ w.1.1.2.2.1) q) ∧
    w.1.1.2.1 = D.map (τ w.1.1.2.2.1) q ∧
    w.1.2 = (extendZero a (fderiv ℝ (D.pos (τ w.1.1.2.2.1)) q (frameValue w)),
      fderiv ℝ (D.map (τ w.1.1.2.2.1)) q (frameValue w))}

variable {τ} (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ v, τ v ∈ Set.Icc (0 : ℝ) 1)

/-- The derivative of the inverse of the motion undoes those of the position and the moved point. -/
theorem fderiv_inv (ht : t ∈ Set.Icc (0 : ℝ) 1) (q ξ : Fin 3 → ℝ) :
    fderiv ℝ (D.inv t) (D.pos t q, D.map t q)
      (fderiv ℝ (D.pos t) q ξ, fderiv ℝ (D.map t) q ξ) = ξ := by
  have h₁ : HasFDerivAt (D.inv t) (fderiv ℝ (D.inv t) (D.pos t q, D.map t q))
      (D.pos t q, D.map t q) :=
    ((D.contDiff_inv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      (D.pos t q, D.map t q)).hasFDerivAt
  have h₂ := h₁.comp q ((D.differentiableAt_pos t q).hasFDerivAt.prodMk
    (D.differentiableAt_map t q).hasFDerivAt)
  have h₃ := h₂.unique ((hasFDerivAt_id q).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (D.inv_apply t ht)))
  exact congrArg (fun T => T ξ) h₃

include hτ hτ' in
/-- The vectors of space frame the relation of a motion. -/
theorem isFramedRegion : IsFramedRegion (D.relation τ) 0 (D.relationGraph τ) := by
  have hv : ∀ {p : Total a 3 l} {q}, D.pos (τ p.2.2.1) q = p.1 → D.map (τ p.2.2.1) q = p.2.1 →
      ∀ {u : (Fin a → ℝ) × (Fin 3 → ℝ)}, u ∈ verticalSpace (D.relation τ) p →
      (fderiv ℝ (D.pos (τ p.2.2.1)) q (fderiv ℝ (D.inv (τ p.2.2.1)) (p.1, p.2.1) u),
        fderiv ℝ (D.map (τ p.2.2.1)) q (fderiv ℝ (D.inv (τ p.2.2.1)) (p.1, p.2.1) u)) = u :=
    fun {p q} h₁ h₂ {u} hu => by
      obtain ⟨ξ, rfl⟩ := (D.mem_verticalSpace_relation_iff hτ hτ' h₁ h₂ u).1 hu
      rw [← h₁, ← h₂, D.fderiv_inv (hτ' _)]
  refine ⟨fun q => ⟨PUnit.unit, WithLp.toLp 2
    (fderiv ℝ (D.inv (τ q.1.1.2.2.1)) (q.1.1.1, q.1.1.2.1) q.1.2)⟩, ?_, ?_, ?_⟩
  · have hp : Continuous fun q : orthantBundle (D.relation τ) 0 => q.1.1 :=
      continuous_fst.comp continuous_subtype_val
    refine (Bundle.Trivial.isInducing_toProd PUnit (EuclideanSpace ℝ (Fin 3))).continuous_iff.2
      (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp
        (((continuous_fderiv D.contDiff_inv).comp
          ((hτ.continuous.comp (continuous_subtype_val.comp hp.snd.snd)).prodMk
            (hp.fst.prodMk hp.snd.fst))).clm_apply (continuous_snd.comp continuous_subtype_val))))
  · rintro p ⟨q, h₁, h₂⟩ -
    let L : verticalSpace (D.relation τ) p →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap ∘ₗ
        (fderiv ℝ (D.inv (τ p.2.2.1)) (p.1, p.2.1)).toLinearMap ∘ₗ Submodule.subtype _
    have hL : Function.Bijective L := by
      refine ⟨fun u u' h => Subtype.ext ?_, fun ξ => ⟨⟨_, (D.mem_verticalSpace_relation_iff hτ hτ'
        h₁ h₂ _).2 ⟨WithLp.ofLp ξ, rfl⟩⟩, ?_⟩⟩
      · have h' : fderiv ℝ (D.inv (τ p.2.2.1)) (p.1, p.2.1) u.1 =
            fderiv ℝ (D.inv (τ p.2.2.1)) (p.1, p.2.1) u'.1 := congrArg (WithLp.ofLp (p := 2)) h
        rw [← hv h₁ h₂ u.2, ← hv h₁ h₂ u'.2, h']
      · change WithLp.toLp 2 (fderiv ℝ (D.inv (τ p.2.2.1)) (p.1, p.2.1) _) = ξ
        rw [← h₁, ← h₂]
        exact congrArg (WithLp.toLp 2) (D.fderiv_inv (hτ' _) q (WithLp.ofLp ξ))
    refine ⟨PUnit.unit, LinearEquiv.ofBijective L hL, fun q hq => ?_⟩
    subst hq
    rfl
  · ext w
    constructor
    · rintro ⟨q, h₁, h₂, h₃⟩
      let p : Total a 3 l :=
        (D.pos (τ w.1.1.2.2.1) q, D.map (τ w.1.1.2.2.1) q, w.1.1.2.2)
      refine ⟨⟨(p, _), ⟨⟨q, rfl, rfl⟩, (D.mem_verticalSpace_relation_iff (p := p) hτ hτ' rfl rfl
        _).2 ⟨frameValue w, rfl⟩⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩,
        Prod.ext (Prod.ext (Prod.ext h₁.symm (Prod.ext h₂.symm rfl)) h₃.symm)
          (TotalSpace.ext rfl (heq_of_eq ?_))⟩
      exact congrArg (WithLp.toLp 2) (D.fderiv_inv (hτ' _) q (frameValue w))
    · rintro ⟨⟨⟨p, u⟩, ⟨⟨q, h₁, h₂⟩, hu⟩, -⟩, rfl⟩
      exact ⟨q, congrArg (extendZero a) h₁.symm, h₂.symm,
        congrArg (fun u : (Fin a → ℝ) × (Fin 3 → ℝ) => (extendZero a u.1, u.2)) (hv h₁ h₂ hu).symm⟩

include hτ' in
/-- The framing does not depend on the point of space outside of the core. -/
theorem mem_relationGraph_of_notMem {w : FramedGraph l} (hw : w ∈ D.relationGraph τ)
    (hC : w.1.1.2.1 ∉ D.core) {q : Fin 3 → ℝ} (hq : q ∉ D.core) :
    (((w.1.1.1, (q, w.1.1.2.2)), w.1.2), w.2) ∈ D.relationGraph τ := by
  obtain ⟨q₀, h₁, h₂, h₃⟩ := hw
  have ht := hτ' w.1.1.2.2.1
  have hq₀ : q₀ ∉ D.core := fun h => hC (h₂ ▸ D.map_mem _ ht q₀ h)
  obtain ⟨e₁, e₂⟩ := D.fderiv_of_notMem ht hq₀
  obtain ⟨e₃, e₄⟩ := D.fderiv_of_notMem ht hq
  refine ⟨q, h₁.trans (congrArg _ (D.pos_of_notMem _ ht q₀ hq₀ q hq)),
    (D.map_of_notMem _ ht q hq).symm, h₃.trans ?_⟩
  rw [e₁, e₂]
  change _ = (extendZero a (fderiv ℝ (D.pos (τ w.1.1.2.2.1)) q (frameValue w)),
    fderiv ℝ (D.map (τ w.1.1.2.2.1)) q (frameValue w))
  rw [e₃, e₄]

variable {D}

include hτ hτ' in
/-- A picture that is adapted to a motion is adapted to its relation. -/
theorem IsAdapted.isAdapted_relation (h : D.IsAdapted P) :
    Supplements.IsAdapted (D.relation τ) P := by
  rintro z hz y ⟨q, h₁, h₂⟩ w
  obtain ⟨e₁, e₂⟩ := h.fderiv_eq hz (hτ' _) h₂ 0 w
  refine (D.mem_verticalSpace_relation_iff hτ hτ' h₁ h₂ _).2 ⟨_, Prod.ext e₁ (e₂.trans ?_)⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]

variable (D) (τ)

/-- The picture on a moved bordism: a point of the picture that is the image of `q` under the motion
gives the image `q` to the point of the moved bordism. -/
def movedPicture (ι : ℕ → ℕ) (P : Set (PicturePoint l)) : Set (PicturePoint l) :=
  {z' | ∃ z ∈ P, ∃ q, D.map (τ z.1.2.2.1) q = z.2.1 ∧
    z'.1 = (push ι z.1.1 + extendZero a (D.pos (τ z.1.2.2.1) q), z.1.2) ∧
    z'.2 = (q, carriedPath (D.jacobian (τ z.1.2.2.1) q) z.2.2)}

variable {τ} {ι : ℕ → ℕ}

/-- A point of a manifold with positions in `ℝ^∞` whose coordinates are those selected by `ι`. -/
def readPoint (ι : ℕ → ℕ) (x : TotalInf 3 l) : TotalInf 3 l := (x.1 ∘ ι, x.2)

/-- The selected coordinates depend continuously on the point. -/
theorem continuous_readPoint : Continuous (readPoint (l := l) ι) :=
  (continuous_pi fun n => (continuous_apply (ι n)).comp continuous_fst).prodMk continuous_snd

variable (hι : ι.Injective) (hιa : ∀ n, a ≤ ι n)

include hι hιa in
/-- The coordinates selected by `ι` of a sum of positions. -/
theorem comp_push_add_extendZero (v : ℕ → ℝ) (y : Fin a → ℝ) :
    (push ι v + extendZero a y) ∘ ι = v :=
  funext fun n => by
    simp [push_apply hι, extendZero, not_lt.2 (hιa n)]

include hιa in
/-- The first coordinates of a sum of positions. -/
theorem push_add_extendZero_apply (v : ℕ → ℝ) (y : Fin a → ℝ) (j : Fin a) :
    (push ι v + extendZero a y) j = y j := by
  rw [Pi.add_apply, push_apply_of_notMem fun ⟨n, hn⟩ => absurd (hιa n) (by omega), zero_add]
  simp [extendZero]

variable {k : Fin 3 → ℕ} {I : ∀ i : Fin 3, IntSimplex (k i) l} {G : Set (FramedGraph l)}
  {θ : Fin (l + 1) →o Fin (J.dim + 1)}

/-- The graph of a moved bordism. -/
theorem mem_baseChange_relationGraph_iff {w' : FramedGraph l} :
    w' ∈ baseChange ι D.core (D.relationGraph τ) G P ↔
      ∃ w ∈ G, ∃ q, IsImageOutside P D.core w.1.1 (D.map (τ w.1.1.2.2.1) q) ∧
        fderiv ℝ (D.map (τ w.1.1.2.2.1)) q (frameValue w') = frameValue w ∧
        w'.1.1 = (push ι w.1.1.1 + extendZero a (D.pos (τ w.1.1.2.2.1) q), w.1.1.2) ∧
        w'.1.2 = (push ι w.1.2.1 +
          extendZero a (fderiv ℝ (D.pos (τ w.1.1.2.2.1)) q (frameValue w')), w.1.2.2) := by
  constructor
  · rintro ⟨w, hw, u, ⟨q, h₁, h₂, h₃⟩, h₄, h₅, h₆, h₇, h₈, h₉⟩
    have e : frameValue w' = frameValue u := congrArg (fun z => WithLp.ofLp (TotalSpace.snd z)) h₉
    rw [h₅] at h₁ h₂ h₃
    rw [← e] at h₃
    have e' : u.1.2.1 = extendZero a _ := congrArg Prod.fst h₃
    exact ⟨w, hw, q, h₂ ▸ h₄, (congrArg Prod.snd h₃).symm.trans h₆, h₁ ▸ h₇, e' ▸ h₈⟩
  · rintro ⟨w, hw, q, h₁, h₂, h₃, h₄⟩
    let t := τ w.1.1.2.2.1
    exact ⟨w, hw, (((extendZero a (D.pos t q), D.map t q, w.1.1.2.2),
      (extendZero a (fderiv ℝ (D.pos t) q (frameValue w')),
        fderiv ℝ (D.map t) q (frameValue w'))), w'.2), ⟨q, rfl, rfl, rfl⟩, h₁, rfl, h₂, h₃, h₄, rfl⟩

include hτ' hι hιa in
/-- A point of a moved bordism determines the point of the bordism and, in the tube, the point of
space that moves to its image. -/
theorem eq_of_push_add_eq (hP : IsPicture J θ I G P) {z : PicturePoint l} (hz : z ∈ P)
    {q q' : Fin 3 → ℝ} (hq : D.map (τ z.1.2.2.1) q = z.2.1) {x : TotalInf 3 l}
    (him : IsImageOutside P D.core x (D.map (τ x.2.2.1) q'))
    (h : ((push ι x.1 + extendZero a (D.pos (τ x.2.2.1) q'), x.2) : TotalInf 3 l) =
      (push ι z.1.1 + extendZero a (D.pos (τ z.1.2.2.1) q), z.1.2)) : x = z.1 ∧ q' = q := by
  obtain rfl : x = z.1 := by
    have := congrArg (readPoint ι) h
    rwa [readPoint, readPoint, comp_push_add_extendZero hι hιa,
      comp_push_add_extendZero hι hιa] at this
  have e₂ : D.pos (τ z.1.2.2.1) q' = D.pos (τ z.1.2.2.1) q := funext fun j =>
    (push_add_extendZero_apply hιa _ _ j).symm.trans
      ((congrFun (congrArg Prod.fst h) j).trans (push_add_extendZero_apply hιa _ _ j))
  have e₃ : D.map (τ z.1.2.2.1) q' = D.map (τ z.1.2.2.1) q := by
    obtain ⟨B, hB⟩ | ⟨hn, -⟩ := him
    · rw [hq]
      exact congrArg (fun z : PicturePoint l => z.2.1) (hP.snd_eq hz hB rfl)
    · exact absurd hz (hn z.2)
  refine ⟨rfl, ?_⟩
  rw [← D.inv_apply _ (hτ' z.1.2.2.1) q', e₂, e₃, D.inv_apply _ (hτ' z.1.2.2.1)]

include hτ' hι hιa in
/-- The vectors of a moved bordism at a point of the moved picture. -/
theorem exists_of_mem_baseChange (hP : IsPicture J θ I G P) {z : PicturePoint l} (hz : z ∈ P)
    {q : Fin 3 → ℝ} (hq : D.map (τ z.1.2.2.1) q = z.2.1) {w' : FramedGraph l}
    (hw' : w' ∈ baseChange ι D.core (D.relationGraph τ) G P)
    (h : w'.1.1 = (push ι z.1.1 + extendZero a (D.pos (τ z.1.2.2.1) q), z.1.2)) :
    ∃ w ∈ G, w.1.1 = z.1 ∧ fderiv ℝ (D.map (τ z.1.2.2.1)) q (frameValue w') = frameValue w ∧
      w'.1.2 = (push ι w.1.2.1 +
        extendZero a (fderiv ℝ (D.pos (τ z.1.2.2.1)) q (frameValue w')), w.1.2.2) := by
  obtain ⟨w, hw, q', him, h₁, h₂, h₃⟩ := (D.mem_baseChange_relationGraph_iff).1 hw'
  obtain ⟨e, rfl⟩ := D.eq_of_push_add_eq hτ' hι hιa hP hz hq him (h₂.symm.trans h)
  rw [e] at h₁ h₃
  exact ⟨w, hw, e, h₁, h₃⟩

/-- The moved bordism has these vectors. -/
theorem exists_mem_baseChange {z : PicturePoint l} (hz : z ∈ P) {q : Fin 3 → ℝ}
    (hq : D.map (τ z.1.2.2.1) q = z.2.1) {w : FramedGraph l} (hw : w ∈ G) (hwz : w.1.1 = z.1)
    {ξ : Fin 3 → ℝ} (hξ : fderiv ℝ (D.map (τ z.1.2.2.1)) q ξ = frameValue w) :
    ∃ w' ∈ baseChange ι D.core (D.relationGraph τ) G P,
      w'.1.1 = (push ι z.1.1 + extendZero a (D.pos (τ z.1.2.2.1) q), z.1.2) ∧
      w'.1.2.2 = w.1.2.2 ∧ frameValue w' = ξ := by
  refine ⟨(((push ι z.1.1 + extendZero a (D.pos (τ z.1.2.2.1) q), z.1.2),
    (push ι w.1.2.1 + extendZero a (fderiv ℝ (D.pos (τ z.1.2.2.1)) q ξ), w.1.2.2)),
    TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 ξ)),
    (D.mem_baseChange_relationGraph_iff).2 ⟨w, hw, q, ?_⟩, rfl, rfl, rfl⟩
  rw [hwz]
  exact ⟨Or.inl ⟨z.2.2, hq ▸ hz⟩, hξ, rfl, rfl⟩

/-- The first coordinates and the coordinates selected by `ι` are linear in enough coordinates. -/
theorem exists_readAmbient (ι : ℕ → ℕ) (a r : ℕ) : ∃ (R : ℕ) (E₁ : Ambient R 3 l →L[ℝ] Fin a → ℝ)
    (E₂ : Ambient R 3 l →L[ℝ] Ambient r 3 l),
    (∀ x, E₁ (headPoint R x) = fun j : Fin a => x.1 j) ∧
    (∀ x, E₂ (headPoint R x) = headPoint r (readPoint ι x)) ∧
    (∀ v, E₁ (headVector l R v) = fun j : Fin a => v.1 j) ∧
    ∀ v, E₂ (headVector l R v) = headVector l r (v.1 ∘ ι, v.2) := by
  have hR : ∀ n : Fin r, ι n < (Finset.range r).sup ι + 1 + a := fun n =>
    (Nat.lt_succ_of_le (Finset.le_sup (f := ι) (Finset.mem_range.2 n.2))).trans_le
      (Nat.le_add_right _ _)
  exact ⟨(Finset.range r).sup ι + 1 + a,
    (ContinuousLinearMap.pi fun j : Fin a =>
      ContinuousLinearMap.proj ⟨j, j.2.trans_le (Nat.le_add_left _ _)⟩).comp
        (ContinuousLinearMap.fst ℝ _ _),
    (ContinuousLinearMap.pi fun n => ContinuousLinearMap.proj ⟨ι n, hR n⟩).prodMap
      (ContinuousLinearMap.id ℝ _), fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The derivative of the inverse of the motion in the directions that keep the time. -/
theorem fderiv_inv_apply (p : (Fin a → ℝ) × (Fin 3 → ℝ)) (u : (Fin a → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (fun p : ℝ × (Fin a → ℝ) × (Fin 3 → ℝ) => D.inv p.1 p.2) (t, p) (0, u) =
      fderiv ℝ (D.inv t) p u := by
  have h := (D.contDiff_inv.differentiable (by simp) (t, p)).hasFDerivAt.comp p
    ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
  exact (congrArg (fun T => T u) h.fderiv).symm

include hτ hτ' hι hιa in
/-- The moved picture is smooth. -/
theorem isSmoothPictureAt_movedPicture (hP : IsPicture J θ I G P) (had : D.IsAdapted P)
    {z' : PicturePoint l} (hz' : z' ∈ D.movedPicture τ ι P) :
    IsSmoothPictureAt (baseChange ι D.core (D.relationGraph τ) G P) (D.movedPicture τ ι P) z' := by
  obtain ⟨z, hz, q, hq, h₁, h₂⟩ := hz'
  obtain ⟨r, ψ, A, hψ, hA, hzA, hloc, hd⟩ := hP.exists_graph hz
  obtain ⟨R, E₁, E₂, hE₁, hE₂, hE₁', hE₂'⟩ := exists_readAmbient (l := l) ι a r
  have hread : readPoint ι z'.1 = z.1 := by
    rw [h₁, readPoint, comp_push_add_extendZero hι hιa]
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Ambient R 3 l → Fin 3 → ℝ,
      ψ' = fun e => D.inv (τ e.2.2) (E₁ e, ψ (E₂ e)) := ⟨_, rfl⟩
  have hψs : ∀ᶠ e in 𝓝 (headPoint R z'.1), ContDiffAt ℝ ∞ ψ' e := by
    have : ∀ᶠ e in 𝓝 (headPoint R z'.1), ContDiffAt ℝ ∞ ψ (E₂ e) :=
      E₂.continuous.continuousAt.eventually (by rw [hE₂, hread]; exact hψ)
    filter_upwards [this] with e he
    rw [hψ']
    exact ContDiffAt.comp (g := fun p : ℝ × (Fin a → ℝ) × (Fin 3 → ℝ) => D.inv p.1 p.2) e
      D.contDiff_inv.contDiffAt ((hτ.comp (contDiff_snd.comp contDiff_snd)).contDiffAt.prodMk
        (E₁.contDiff.contDiffAt.prodMk (he.comp e E₂.contDiff.contDiffAt)))
  -- at the points of the moved picture this is the point of space
  have hval : ∀ {x : TotalInf 3 l} {q' : Fin 3 → ℝ},
      D.map (τ x.2.2.1) q' = ψ (headPoint r x) →
      ψ' (headPoint R (push ι x.1 + extendZero a (D.pos (τ x.2.2.1) q'), x.2)) = q' := by
    intro x q' h
    have e₁ : (fun j : Fin a => (push ι x.1 + extendZero a (D.pos (τ x.2.2.1) q')) j) =
        D.pos (τ x.2.2.1) q' := funext (push_add_extendZero_apply hιa _ _)
    simp only [hψ', hE₁, hE₂, readPoint, comp_push_add_extendZero hι hιa, e₁, ← h]
    exact D.inv_apply _ (hτ' _) q'
  have hz₁ : z.2.1 = ψ (headPoint r z.1) := congrArg Prod.fst hzA
  have hz'q : ψ' (headPoint R z'.1) = q := h₁ ▸ hval (hq.trans hz₁)
  refine ⟨R, ψ', fun x => carriedPath (D.jacobian (τ x.2.2.1) (ψ' (headPoint R x)))
    (A (readPoint ι x)), hψs, ?_, ?_, fun w' hw' hwz => ?_⟩
  · have hs : Continuous fun x : TotalInf 3 l => τ x.2.2.1 :=
      hτ.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hA' : ContinuousAt (fun x => A (readPoint ι x)) z'.1 :=
      ContinuousAt.comp (g := A) (by rw [hread]; exact hA) continuous_readPoint.continuousAt
    have hψ'' : ContinuousAt (fun x => ψ' (headPoint R x)) z'.1 :=
      ContinuousAt.comp (g := ψ') hψs.self_of_nhds.continuousAt
        (continuous_headPoint R).continuousAt
    have hJ : ContinuousAt (fun x : TotalInf 3 l => D.jacobian (τ x.2.2.1) (ψ' (headPoint R x)))
        z'.1 :=
      ContinuousAt.comp (g := fun p : ℝ × (Fin 3 → ℝ) => D.jacobian p.1 p.2)
        (f := fun x : TotalInf 3 l => (τ x.2.2.1, ψ' (headPoint R x)))
        D.continuous_jacobian.continuousAt (hs.continuousAt.prodMk hψ'')
    exact ContinuousAt.comp (g := fun p : Matrix (Fin 3) (Fin 3) ℝ ×
      C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ) => carriedPath p.1 p.2)
      (f := fun x : TotalInf 3 l => (D.jacobian (τ x.2.2.1) (ψ' (headPoint R x)),
        A (readPoint ι x)))
      continuous_carriedPath.continuousAt (hJ.prodMk hA')
  · filter_upwards [continuous_readPoint.continuousAt.eventually
      (show ∀ᶠ x in 𝓝 (readPoint ι z'.1), _ by rw [hread]; exact hloc)] with x' hx'
    rintro ⟨w', hw', hwx⟩ u
    obtain ⟨w, hw, q₁, him, -, e₀, -⟩ := (D.mem_baseChange_relationGraph_iff).1 hw'
    have e₁ := hwx.symm.trans e₀
    have hr : readPoint ι x' = w.1.1 := by
      rw [e₁, readPoint, comp_push_add_extendZero hι hιa]
    rw [hr] at hx'
    have hP' := hx' ⟨w, hw, rfl⟩
    have hmem := (hP' (ψ (headPoint r w.1.1), A w.1.1)).2 rfl
    have hq₁ : D.map (τ w.1.1.2.2.1) q₁ = ψ (headPoint r w.1.1) := by
      obtain ⟨B, hB⟩ | ⟨hn, -⟩ := him
      · exact congrArg Prod.fst ((hP' _).1 hB)
      · exact absurd hmem (hn _)
    have e₂ : ψ' (headPoint R x') = q₁ := e₁ ▸ hval hq₁
    have e₃ : x'.2 = w.1.1.2 := by rw [e₁]
    rw [e₂, hr, e₃]
    constructor
    · rintro ⟨z₂, hz₂, q₂, hq₂, e₄, e₅⟩
      obtain ⟨e₆, rfl⟩ := D.eq_of_push_add_eq hτ' hι hιa hP hz₂ hq₂ him (e₁.symm.trans e₄)
      have e₇ : z₂.2.2 = A w.1.1 := congrArg Prod.snd ((hP' z₂.2).1 (e₆ ▸ hz₂))
      exact e₅.trans (by rw [e₇, e₆])
    · rintro rfl
      exact ⟨_, hmem, q₁, hq₁, e₁, rfl⟩
  · obtain ⟨w, hw, hwz', e₁, e₂⟩ :=
      D.exists_of_mem_baseChange hτ' hι hιa hP hz hq hw' (hwz.trans h₁)
    obtain ⟨f₁, f₂⟩ := had.fderiv_eq hz (hτ' z.1.2.2.1) hq 0 (frameValue w)
    have hB : z'.2.2 0 *ᵥ frameValue w' = frameValue w' + (z.2.2 0 - 1) *ᵥ frameValue w := by
      rw [h₂]
      change carriedPath _ _ 0 *ᵥ _ = _
      rw [carriedPath_apply, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        jacobian_mulVec, e₁]
    have hpt : (τ (headPoint R z'.1).2.2, E₁ (headPoint R z'.1), ψ (E₂ (headPoint R z'.1))) =
        (τ z.1.2.2.1, D.pos (τ z.1.2.2.1) q, D.map (τ z.1.2.2.1) q) := by
      rw [hE₁, hE₂, hread, ← hz₁, ← hq, h₁]
      exact Prod.ext rfl (Prod.ext (funext (push_add_extendZero_apply hιa _ _)) rfl)
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ (headPoint r z.1)) (E₂ (headPoint R z'.1)) := by
      rw [hE₂, hread]
      exact (hψ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    let S : Ambient R 3 l →L[ℝ] Fin (l + 1) → ℝ :=
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _).comp (ContinuousLinearMap.snd ℝ (Fin R → ℝ) _)
    have hτd : HasFDerivAt (fun e : Ambient R 3 l => τ e.2.2) _ (headPoint R z'.1) :=
      HasFDerivAt.comp (g := τ) (f := S) (headPoint R z'.1)
        (hτ.differentiable (by simp) (headPoint R z'.1).2.2).hasFDerivAt S.hasFDerivAt
    have hd' := ((D.contDiff_inv.differentiable (by simp) _).hasFDerivAt.comp (headPoint R z'.1)
      (hτd.prodMk (E₁.hasFDerivAt.prodMk (hψd.comp _ E₂.hasFDerivAt)))).fderiv
    rw [hψ']
    refine (congrArg (fun T => T (headVector l R w'.1.2)) hd').trans ?_
    have e₃ : (fderiv ℝ τ (headPoint R z'.1).2.2 ∘SL S) (headVector l R w'.1.2) = 0 :=
      map_zero (fderiv ℝ τ (headPoint R z'.1).2.2)
    have e₄ : E₁ (headVector l R w'.1.2) = fderiv ℝ (D.pos (τ z.1.2.2.1)) q (frameValue w') := by
      rw [hE₁', e₂]
      exact funext (push_add_extendZero_apply hιa _ _)
    have e₅ : (fderiv ℝ ψ (headPoint r z.1) ∘SL E₂) (headVector l R w'.1.2) =
        z.2.2 0 *ᵥ frameValue w := by
      rw [ContinuousLinearMap.comp_apply, hE₂', e₂, comp_push_add_extendZero hι hιa]
      exact hd w hw hwz'
    have e₆ : z.2.2 0 *ᵥ frameValue w = frameValue w + (z.2.2 0 - 1) *ᵥ frameValue w := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
    have e₇ := D.fderiv_inv (hτ' z.1.2.2.1) q (frameValue w' + (z.2.2 0 - 1) *ᵥ frameValue w)
    rw [map_add, map_add, f₁, f₂, add_zero, e₁, ← e₆] at e₇
    rw [hB, ← e₇, ← fderiv_inv_apply, ← hpt, ← e₃, ← e₄, ← e₅]
    rfl

/-- Over the intervals of the last direction the carried path keeps the vectors without a last
coordinate. -/
theorem carriedPath_mulVec_two {A : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)}
    {s : ExtSimplex J.dim} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : J.InSlab 2 (D.map t q, s))
    {v : Fin 3 → ℝ} (h : (A 0 *ᵥ fderiv ℝ (D.map t) q v) 2 = 0) :
    (carriedPath (D.jacobian t q) A 0 *ᵥ v) 2 = 0 := by
  rw [carriedPath_apply, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, jacobian_mulVec,
    Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, h, Matrix.one_mulVec, Matrix.one_mulVec,
    D.fderiv_map_apply_two ht hs, zero_sub, add_neg_cancel]

/-- The points that move over the intervals of the last direction lie over them. -/
theorem inSlab_two_of_map (ht : t ∈ Set.Icc (0 : ℝ) 1) {s : ExtSimplex J.dim}
    (h : J.InSlab 2 (D.map t q, s)) : J.InSlab 2 (q, s) :=
  have e : D.map t q 2 = q 2 := (D.height t ht q s h).self_of_nhds
  h.imp fun _ hj => ⟨hj.1.trans_eq e, e.symm.trans_le hj.2⟩

/-- Over the intervals of the last direction the carried path has the values of the path over the
moved point, up to the last coordinate. -/
theorem exists_carriedPath_mulVec_eq {A : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)}
    (hA : ∀ r, D.jacobian t q * (A r - 1) = A r - 1) {s : ExtSimplex J.dim}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : J.InSlab 2 (D.map t q, s)) {c u : Fin 3 → ℝ}
    (h0 : (A 0 *ᵥ c) 0 = fderiv ℝ (D.map t) q (Function.update u 2 0) 0)
    (h1 : (A 0 *ᵥ c) 1 = fderiv ℝ (D.map t) q (Function.update u 2 0) 1)
    (h2 : (A 0 *ᵥ c) 2 = 0) :
    ∃ v, fderiv ℝ (D.map t) q v = c ∧ (carriedPath (D.jacobian t q) A 0 *ᵥ v) 0 = u 0 ∧
      (carriedPath (D.jacobian t q) A 0 *ᵥ v) 1 = u 1 := by
  have h : A 0 *ᵥ c = D.jacobian t q *ᵥ Function.update u 2 0 := by
    rw [jacobian_mulVec]
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2.trans ((D.fderiv_map_apply_two ht hs _).trans (Function.update_self _ _ _)).symm
  obtain ⟨v, hv, hv'⟩ := exists_carriedPath_mulVec hA h
  exact ⟨v, (D.jacobian_mulVec _ _ _).symm.trans hv, by simp [hv'], by simp [hv']⟩

include hτ hτ' hι hιa in
/-- **The moved picture.**  A picture that is adapted to the motion moves along. -/
theorem isPicture_movedPicture (hG : ∀ w ∈ G, ∃ w₀ ∈ G, w₀.1.1 = w.1.1 ∧ frameValue w₀ = 0)
    (hP : IsPicture J θ I G P) (had : D.IsAdapted P) :
    IsPicture J θ I (baseChange ι D.core (D.relationGraph τ) G P) (D.movedPicture τ ι P) := by
  have htarget : ∀ {z : PicturePoint l} {q : Fin 3 → ℝ}, D.map (τ z.1.2.2.1) q = z.2.1 →
      z.target θ = (D.map (τ z.1.2.2.1) q, ExtSimplex.map θ z.1.2.2) := fun h => Prod.ext h.symm rfl
  refine ⟨?_, fun z' hz' => D.isSmoothPictureAt_movedPicture hτ hτ' hι hιa hP had hz', ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro z' ⟨z, hz, q, hq, h₁, -⟩
    obtain ⟨w, hw, hwz⟩ := hP.support z hz
    obtain ⟨w₀, hw₀, hw₀', h0⟩ := hG w hw
    obtain ⟨w', hw', hwz', -⟩ := D.exists_mem_baseChange (ι := ι) hz hq hw₀ (hw₀'.trans hwz)
      (ξ := 0) (by rw [map_zero, h0])
    exact ⟨w', hw', hwz'.trans h₁.symm⟩
  · rintro ⟨_, _⟩ ⟨z, hz, q, hq, rfl, rfl⟩
    obtain ⟨hb, hn⟩ := hP.mapsTo z hz
    have ht := hτ' z.1.2.2.1
    rw [htarget hq] at hb hn
    refine ⟨D.box _ ht q _ hb, fun h => hn.1 ?_, fun h => hn.2 ?_⟩
    · rw [D.map_of_notMem _ ht q (D.notMem_core _ (Or.inl h))]
      exact h
    · rw [D.map_of_notMem _ ht q (D.notMem_core _ (Or.inr h))]
      exact h
  · rintro ⟨_, _⟩ ⟨z, hz, q, hq, rfl, rfl⟩ t ht
    rw [det_carriedPath (had.jacobian_mul hz (hτ' _) hq)]
    exact hP.det_pos z hz t ht
  · rintro ⟨_, _⟩ ⟨z, hz, q, hq, rfl, rfl⟩
    change carriedPath _ _ 1 = 1
    rw [carriedPath_apply, hP.path_one z hz, sub_self, zero_mul, add_zero]
  · rintro ⟨_, _⟩ ⟨z, hz, q, hq, rfl, rfl⟩ w
    have hL := had.jacobian_mul hz (hτ' _) hq
    by_cases hdet : (z.2.2 0).det = 0
    · obtain ⟨hs, h⟩ := hP.singular z hz hdet
      obtain ⟨c, h0, h1⟩ := hP.submersion z hz
        (fderiv ℝ (D.map (τ z.1.2.2.1)) q (Function.update w 2 0))
      rw [htarget hq] at hs
      obtain ⟨v, -, hv⟩ := D.exists_carriedPath_mulVec_eq hL (hτ' _) hs h0 h1 (h c)
      exact ⟨v, hv⟩
    · rw [← det_carriedPath hL] at hdet
      have h := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
      refine ⟨(carriedPath (D.jacobian (τ z.1.2.2.1) q) z.2.2 0)⁻¹ *ᵥ w, ?_⟩
      rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
      exact ⟨rfl, rfl⟩
  · rintro ⟨_, _⟩ ⟨z, hz, q, hq, rfl, rfl⟩ hdet
    rw [det_carriedPath (had.jacobian_mul hz (hτ' _) hq)] at hdet
    obtain ⟨hs, h⟩ := hP.singular z hz hdet
    rw [htarget hq] at hs
    exact ⟨D.inSlab_two_of_map (hτ' _) hs, fun v => D.carriedPath_mulVec_two (hτ' _) hs (h _)⟩
  · rintro ⟨_, _⟩ ⟨z, hz, q, hq, rfl, rfl⟩
    exact hP.avoids z hz
  · rintro ⟨_, _⟩ ⟨z, hz, q, hq, rfl, rfl⟩ hc
    obtain ⟨hs, h₁, h₂⟩ := hP.cut z hz hc
    rw [htarget hq] at hs
    refine ⟨D.inSlab_two_of_map (hτ' _) hs, fun w' hw' hwz h0 => ?_, fun u => ?_⟩
    · obtain ⟨w, hw, hwz', e₁, e₂⟩ := D.exists_of_mem_baseChange hτ' hι hιa hP hz hq hw' hwz
      refine D.carriedPath_mulVec_two (hτ' _) hs ?_
      rw [e₁]
      exact h₁ w hw hwz' (by rwa [e₂] at h0)
    · obtain ⟨w, hw, hwz, h0, hu₀, hu₁⟩ := h₂
        (fderiv ℝ (D.map (τ z.1.2.2.1)) q (Function.update u 2 0))
      obtain ⟨v, hv, hv₀⟩ := D.exists_carriedPath_mulVec_eq (had.jacobian_mul hz (hτ' _) hq)
        (hτ' _) hs hu₀ hu₁ (h₁ w hw hwz h0)
      obtain ⟨w', hw', hwz', e₁, e₂⟩ := D.exists_mem_baseChange (ι := ι) hz hq hw hwz hv
      exact ⟨w', hw', hwz', e₁ ▸ h0, e₂ ▸ hv₀⟩
  · rintro x ⟨w', hw', hwx⟩ hx O hO hslab
    obtain ⟨w, hw, q₀, him, -, e₁, -⟩ := (D.mem_baseChange_relationGraph_iff).1 hw'
    have hn : ∀ z ∈ P, z.1 ≠ w.1.1 := fun z hz hzw => by
      obtain ⟨B, hB⟩ | ⟨hn, -⟩ := him
      · exact hx (x, (q₀, _)) ⟨_, hB, q₀, rfl, hwx.symm.trans e₁, rfl⟩ rfl
      · exact hn z.2 (hzw ▸ hz)
    have hr : readPoint ι x = w.1.1 := by
      rw [← hwx]
      change readPoint ι w'.1.1 = _
      rw [e₁, readPoint, comp_push_add_extendZero hι hιa]
    have key := hP.collapse w.1.1 ⟨w, hw, rfl⟩ hn (O ∩ {y | y.1 ∉ D.core})
      (hO.inter (D.isClosed_core.isOpen_compl.preimage continuous_fst))
      fun y hy hy' => ⟨hslab y hy hy', D.notMem_core y hy'⟩
    rw [← hr] at key
    filter_upwards [continuous_readPoint.continuousAt.eventually key] with x' hx'
    rintro ⟨_, _⟩ ⟨z, hz, q, hq, rfl, rfl⟩ rfl
    obtain ⟨hzO, hzC⟩ := hx' z hz (by rw [readPoint, comp_push_add_extendZero hι hιa])
    have hq' : q ∉ D.core := fun h => hzC (hq ▸ D.map_mem _ (hτ' _) q h)
    rwa [htarget hq, D.map_of_notMem _ (hτ' _) q hq'] at hzO

end RegionMotion

end Supplements
