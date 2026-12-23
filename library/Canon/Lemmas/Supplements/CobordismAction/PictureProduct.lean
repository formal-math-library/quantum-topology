import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Bordism.Higher.EquationFamily
import Canon.Lemmas.Supplements.CobordismAction.PictureBord

/-!
# Products of framed bordisms over a picture

A framed bordism with a picture in a cell and a relation between positions in `ℝ^a` and points of
the strand region have a product: the points of the bordism together with the positions that are
related to their images.  When the relation is given by equations which are transverse to the
submersions that pictures are, and does not depend on the point of space outside of a core which
keeps off the ends of the strand region, the product is a family of bordisms again.  Graphs of
pictures, pull backs of bordisms along maps of the strand region, and the strands and beads of a
picture are of this form.

## Main definitions

* `Supplements.IsRelationAt J θ E H p`: near `p` the equation `H` gives the relation `E`.
* `Supplements.IsPictureRelation J θ C E b`: relations that have products with pictures.
* `Supplements.pictureProduct σ P ρ ε C E`: the product.
* `Supplements.IsPictureRelation.family`: the family of the product.

## Main results

* `Supplements.IsPictureRelation.mem_verticalSpace_iff`: its vertical vectors in the tube.
* `Supplements.IsPictureRelation.mem_verticalSpace_iff_off`: its vertical vectors off the tube.
-/

open scoped ContDiff Matrix Topology
open Bundle HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {r r' a b l : ℕ} {k : Fin 3 → ℕ} {J : Cell} {θ : Fin (l + 1) →o Fin (J.dim + 1)}

/-- The families of framed bordisms of dimension three in `ℝ^r × ℝ³`. -/
abbrev FramedFamily (r : ℕ) (k : Fin 3 → ℕ) (l : ℕ) : Type :=
  StrSimplex (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k l

/-- The coordinates in the framing of a vertical vector. -/
def framedValue (σ : FramedFamily r k l) (x : σ.M) (v : verticalSpace σ.M x.1) : Fin 3 → ℝ :=
  WithLp.ofLp (σ.triv x v : EuclideanSpace ℝ (Fin 3))

variable {σ : FramedFamily r k l} {P : Set (PicturePoint l)}

/-- The inclusion of `ℝ^r` in `ℝ^∞` is continuous on the spaces of families. -/
theorem continuous_toInf : Continuous (Total.toInf : Total r 3 l → TotalInf 3 l) := by
  refine (continuous_pi fun i => ?_).prodMk continuous_snd
  by_cases h : i < r
  · exact ((continuous_apply (⟨i, h⟩ : Fin r)).comp continuous_fst).congr fun x => by
      simp [extendZero, h]
  · exact (continuous_const (y := (0 : ℝ))).congr fun x => by simp [extendZero, h]

/-- Near a point of the tube a picture of a family in `ℝ^r × ℝ³` is a smooth function of the point,
with the derivative that the picture has. -/
theorem IsPicture.exists_extension (h : IsPicture J θ σ.I σ.graphInf P) {x : Total r 3 l}
    {u : (Fin 3 → ℝ) × C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)} (hz : (x.toInf, u) ∈ P) :
    ∃ ψ : Ambient r 3 l → Fin 3 → ℝ, (∀ᶠ e in 𝓝 x.toAmbient, ContDiffAt ℝ ∞ ψ e) ∧
      (∀ᶠ y in 𝓝 x, y ∈ σ.M → ∃ A, ∀ u', (y.toInf, u') ∈ P ↔ u' = (ψ y.toAmbient, A)) ∧
      ∀ (hx : x ∈ σ.M) (v : verticalSpace σ.M x),
        fderiv ℝ ψ x.toAmbient (v.1.1, v.1.2, 0) = u.2 0 *ᵥ framedValue σ ⟨x, hx⟩ v := by
  obtain ⟨r', ψ, A, hψ, -, hloc, hd⟩ := h.smooth _ hz
  let L : Ambient r 3 l →L[ℝ] Ambient r' 3 l := LinearMap.toContinuousLinearMap
    { toFun := fun e => (fun i => extendZero r e.1 i, e.2)
      map_add' := fun e e' => Prod.ext (funext fun i => by
        by_cases hi : (i : ℕ) < r <;> simp [extendZero, hi]) rfl
      map_smul' := fun c e => Prod.ext (funext fun i => by
        by_cases hi : (i : ℕ) < r <;> simp [extendZero, hi]) rfl }
  have hL : ∀ y : Total r 3 l, L y.toAmbient = headPoint r' y.toInf := fun y => rfl
  have hLx := hL x
  refine ⟨ψ ∘ L, ?_, ?_, fun hx v => ?_⟩
  · rw [← hLx] at hψ
    exact (L.continuous.continuousAt.eventually hψ).mono fun e he => he.comp e L.contDiff.contDiffAt
  · filter_upwards [continuous_toInf.continuousAt.eventually hloc] with y hy hyM
    refine ⟨A y.toInf, hy ?_⟩
    rw [show FramedGraph.support σ.graphInf = Total.toInf '' σ.M from σ.image_graphInf]
    exact Set.mem_image_of_mem _ hyM
  · have hψx : HasFDerivAt ψ (fderiv ℝ ψ (headPoint r' x.toInf)) (L x.toAmbient) :=
      ((hψ.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
    rw [(hψx.comp x.toAmbient L.hasFDerivAt).fderiv]
    exact hd ((x.toInf, (extendZero r v.1.1, v.1.2)), σ.total ⟨(x, v.1), hx, v.2⟩)
      ⟨⟨(x, v.1), hx, v.2⟩, rfl⟩ rfl

/-- Near its point `p` the relation `E` between positions in `ℝ^a` and points of space, over the
parameters, consists of the zeros of `H`, a smooth map whose derivative is onto on the vectors
without parameter, and over the intervals of the last direction of the cell already on those among
them that are horizontal in space. -/
structure IsRelationAt (J : Cell) (θ : Fin (l + 1) →o Fin (J.dim + 1)) (E : Set (Total a 3 l))
    (H : Ambient a 3 l → Fin b → ℝ) (p : Total a 3 l) : Prop where
  /-- The equation is smooth. -/
  smooth : ∀ᶠ e in 𝓝 p.toAmbient, ContDiffAt ℝ ∞ H e
  /-- The relation is given by the equation. -/
  mem_iff : ∀ᶠ q in 𝓝 p, q ∈ E ↔ H q.toAmbient = 0
  /-- The derivative of the equation is onto. -/
  surjective : ∀ w, ∃ u : (Fin a → ℝ) × (Fin 3 → ℝ), fderiv ℝ H p.toAmbient (u.1, u.2, 0) = w
  /-- Over the intervals it is onto on horizontal vectors. -/
  slab : J.InSlab 2 (p.2.1, ExtSimplex.map θ p.2.2) → ∀ w, ∃ u : (Fin a → ℝ) × (Fin 3 → ℝ),
    u.2 2 = 0 ∧ fderiv ℝ H p.toAmbient (u.1, u.2, 0) = w

/-- The vertical vectors of a relation are the solutions of the linearised equation. -/
theorem IsRelationAt.mem_verticalSpace_iff {E : Set (Total a 3 l)} {H : Ambient a 3 l → Fin b → ℝ}
    {p : Total a 3 l} (h : IsRelationAt J θ E H p) (hp : p ∈ E)
    (w : (Fin a → ℝ) × (Fin 3 → ℝ)) :
    w ∈ verticalSpace E p ↔ fderiv ℝ H p.toAmbient (w.1, w.2, 0) = 0 := by
  have hbox : IsSubmersiveOnAt (a + 3 + l) (Set.range Total.toAmbient) (simplexProj a 3 l)
      (simplexDirection l) p.toAmbient := by
    refine isSubmersiveOnAt_affine (Ambient.simplexSum a 3 l) (fun _ => 1)
      (Ambient.simplexSum_surjective a 3 l) ?_ isOpen_univ (Set.mem_univ _)
      (by rw [Total.range_toAmbient]) _ _ ?_ (fun e he => (Ambient.simplexSum_eq_zero_iff e).1 he)
      fun w hw => ⟨(0, 0, w), (Ambient.simplexSum_eq_zero_iff _).2 hw, rfl⟩
    · rw [finrank_ambient]
      omega
    · exact (Total.range_toAmbient a 3 l).le ⟨p, rfl⟩
  let D : (Fin a → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] Fin b → ℝ :=
    (fderiv ℝ H p.toAmbient).toLinearMap ∘ₗ
      LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin 3 → ℝ) (Fin (l + 1) → ℝ))
  have hb : b ≤ a + 3 := by
    have := LinearMap.finrank_le_finrank_of_surjective (f := D) h.surjective
    simpa using this
  have hbot : ∀ u : (Fin a → ℝ) × (Fin 3 → ℝ), ((u.1, u.2, 0) : Ambient a 3 l) ∈
      tangentSpace (Set.range Total.toAmbient) p.toAmbient := fun u =>
    mem_tangentSpace_of_hasDerivAt (γ := fun s => p.toAmbient + s • (u.1, u.2, 0))
      (hasDerivAt_line _ _) (by simp) (Filter.Eventually.of_forall fun s =>
        ⟨(p.1 + s • u.1, p.2.1 + s • u.2, p.2.2), by simp [Total.toAmbient]⟩)
  refine ((isSubmersiveOnAt_of_equation (P := ContinuousLinearMap.id ℝ (Ambient a 3 l))
    (d' := a + 3 + l - b) (N := Total.toAmbient '' E) Function.surjective_id h.smooth ?_ (by omega)
    (fun z => ?_) ⟨p, hp, rfl⟩ hbox).2 (w.1, w.2, 0)).trans (and_iff_right (hbot w))
  · filter_upwards [Total.eventually_forall_toAmbient_eq h.mem_iff] with e he
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, rfl⟩, (he z rfl).1 hz⟩
    · rintro ⟨⟨z, rfl⟩, hz⟩
      exact ⟨z, (he z rfl).2 hz, rfl⟩
  · obtain ⟨u, hu⟩ := h.surjective z
    exact ⟨(u.1, u.2, 0), hbot u, rfl, hu⟩

/-- The relation `E` between positions in `ℝ^a` and points of space, over the parameters, is closed,
bounded in the positions and given by `b` equations near each of its points.  Outside of the closed
core `C`, which keeps off the intervals of the first two directions of `J`, it does not depend on
the point of space. -/
structure IsPictureRelation (J : Cell) (θ : Fin (l + 1) →o Fin (J.dim + 1)) (C : Set (Fin 3 → ℝ))
    (E : Set (Total a 3 l)) (b : ℕ) : Prop where
  /-- The relation is given by equations. -/
  equation : ∀ p ∈ E, ∃ H : Ambient a 3 l → Fin b → ℝ, IsRelationAt J θ E H p
  /-- The positions are bounded. -/
  bounded : Bornology.IsBounded (Prod.fst '' E)
  /-- The relation is closed. -/
  closed : IsClosed E
  /-- The core is closed. -/
  isClosed_core : IsClosed C
  /-- The core keeps off the ends of the strand region. -/
  core : ∀ y ∈ boxFamily J.I, J.InSlab 0 y ∨ J.InSlab 1 y → y.1 ∉ C
  /-- Outside of the core the relation does not depend on the point of space. -/
  constant : ∀ p ∈ E, p.2.1 ∉ C → ∀ q ∉ C, (p.1, q, p.2.2) ∈ E

variable {ρ : (Fin r' → ℝ) →L[ℝ] Fin r → ℝ} {ε : (Fin r' → ℝ) →L[ℝ] Fin a → ℝ}
  {C : Set (Fin 3 → ℝ)} {E : Set (Total a 3 l)}

/-- The point `q` of space is the image of `x` under the picture `P`, or `x` is off the tube and `q`
is outside of `C`. -/
def IsImageOutside (P : Set (PicturePoint l)) (C : Set (Fin 3 → ℝ)) (x : TotalInf 3 l)
    (q : Fin 3 → ℝ) : Prop :=
  (∃ B, (x, q, B) ∈ P) ∨ (∀ u, (x, u) ∉ P) ∧ q ∉ C

/-- The product of a family of framed bordisms with a picture and a relation: the points of
`ℝ^r' × ℝ³` over the family, with positions in `ℝ^r` read by `ρ`, whose positions in `ℝ^a`, read by
`ε`, are related to the image under the picture, or off the tube to the points outside of `C`. -/
def pictureProduct (σ : FramedFamily r k l) (P : Set (PicturePoint l))
    (ρ : (Fin r' → ℝ) →L[ℝ] Fin r → ℝ) (ε : (Fin r' → ℝ) →L[ℝ] Fin a → ℝ) (C : Set (Fin 3 → ℝ))
    (E : Set (Total a 3 l)) : Set (Total r' 3 l) :=
  {x | (ρ x.1, x.2) ∈ σ.M ∧
    ∃ q, IsImageOutside P C (Total.toInf (ρ x.1, x.2)) q ∧ (ε x.1, q, x.2.2) ∈ E}

namespace IsPictureRelation

/-- The map that reads the positions in `ℝ^a`, the value of a function `ψ` of the points over the
family and the parameters. -/
def relationMap (ρ : (Fin r' → ℝ) →L[ℝ] Fin r → ℝ) (ε : (Fin r' → ℝ) →L[ℝ] Fin a → ℝ)
    (ψ : Ambient r 3 l → Fin 3 → ℝ) (e : Ambient r' 3 l) : Ambient a 3 l :=
  (ε e.1, ψ (HasEquationOver.ambientMap 3 l ρ e), e.2.2)

/-- The derivative of the reading of the relation. -/
theorem fderiv_relationMap {ψ : Ambient r 3 l → Fin 3 → ℝ} {x : Total r' 3 l}
    (hψ : ContDiffAt ℝ ∞ ψ (Total.toAmbient (ρ x.1, x.2))) (u : (Fin r' → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (relationMap ρ ε ψ) x.toAmbient (u.1, u.2, 0) =
      (ε u.1, fderiv ℝ ψ (Total.toAmbient (ρ x.1, x.2)) (ρ u.1, u.2, 0), 0) := by
  have h₁ : HasFDerivAt (fun e : Ambient r' 3 l => ε e.1)
      (ε.comp (ContinuousLinearMap.fst ℝ _ _)) x.toAmbient :=
    ε.hasFDerivAt.comp x.toAmbient hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun e => ψ (HasEquationOver.ambientMap 3 l ρ e))
      ((fderiv ℝ ψ (Total.toAmbient (ρ x.1, x.2))).comp (HasEquationOver.ambientMap 3 l ρ))
      x.toAmbient :=
    (hψ.differentiableAt (by simp)).hasFDerivAt.comp x.toAmbient
      (HasEquationOver.ambientMap 3 l ρ).hasFDerivAt
  have h₃ : HasFDerivAt (fun e : Ambient r' 3 l => e.2.2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) x.toAmbient :=
    hasFDerivAt_snd.comp x.toAmbient hasFDerivAt_snd
  have h₄ : HasFDerivAt (relationMap ρ ε ψ) _ x.toAmbient := h₁.prodMk (h₂.prodMk h₃)
  rw [h₄.fderiv]
  rfl

/-- The reading of positions in `ℝ^r` is continuous on the spaces of families. -/
theorem continuous_read : Continuous fun y : Total r' 3 l => ((ρ y.1, y.2) : Total r 3 l) :=
  (ρ.continuous.comp continuous_fst).prodMk continuous_snd

/-- The reading of a relation at the value of a smooth function is continuous. -/
theorem continuousAt_read {ψ : Ambient r 3 l → Fin 3 → ℝ} {x : Total r' 3 l}
    (hψ : ContDiffAt ℝ ∞ ψ (Total.toAmbient (ρ x.1, x.2))) :
    ContinuousAt (fun y : Total r' 3 l =>
      ((ε y.1, ψ (Total.toAmbient (ρ y.1, y.2)), y.2.2) : Total a 3 l)) x := by
  refine (ε.continuous.comp continuous_fst).continuousAt.prodMk (ContinuousAt.prodMk ?_
    (continuous_snd.comp continuous_snd).continuousAt)
  exact hψ.continuousAt.comp (f := fun y : Total r' 3 l =>
    Total.toAmbient (ρ y.1, y.2)) (Total.continuous_toAmbient.comp continuous_read).continuousAt

/-- Let a set near its point `x` consist of the points over the family whose positions in `ℝ^a` are
related to the value of the smooth function `ψ`.  It is given by the equation of the relation at
this value, if this equation is transverse to the family. -/
theorem hasEquationOver_comp (hρε : Function.Bijective fun y => (ρ y, ε y))
    {N : Set (Total r' 3 l)} {x : Total r' 3 l} {ψ : Ambient r 3 l → Fin 3 → ℝ}
    (hψ : ∀ᶠ e in 𝓝 (Total.toAmbient (ρ x.1, x.2)), ContDiffAt ℝ ∞ ψ e)
    (hN : ∀ y ∈ N, (ρ y.1, y.2) ∈ σ.M)
    (hloc : ∀ᶠ y in 𝓝 x, (ρ y.1, y.2) ∈ σ.M → (y ∈ N ↔
      (ε y.1, ψ (Total.toAmbient (ρ y.1, y.2)), y.2.2) ∈ E))
    {p : Total a 3 l} (hp : (ε x.1, ψ (Total.toAmbient (ρ x.1, x.2)), x.2.2) = p)
    {H : Ambient a 3 l → Fin b → ℝ} (hH : IsRelationAt J θ E H p)
    (htr : ∀ w, ∃ (v : verticalSpace σ.M (ρ x.1, x.2)) (y : Fin a → ℝ), fderiv ℝ H p.toAmbient
      (y, fderiv ℝ ψ (Total.toAmbient (ρ x.1, x.2)) (v.1.1, v.1.2, 0), 0) = w)
    (hcut : ∀ i, InCut σ.I i (Total.toInf (ρ x.1, x.2)) → ∀ w,
      ∃ (v : verticalSpace σ.M (ρ x.1, x.2)) (y : Fin a → ℝ), (∀ j, i ≤ j → v.1.2 j = 0) ∧
        fderiv ℝ H p.toAmbient
          (y, fderiv ℝ ψ (Total.toAmbient (ρ x.1, x.2)) (v.1.1, v.1.2, 0), 0) = w) :
    HasEquationOver σ.toPBordSimplex ρ N (H ∘ relationMap ρ ε ψ) x ∧
      ∀ u : (Fin r' → ℝ) × (Fin 3 → ℝ), fderiv ℝ (H ∘ relationMap ρ ε ψ) x.toAmbient (u.1, u.2, 0) =
        fderiv ℝ H p.toAmbient
          (ε u.1, fderiv ℝ ψ (Total.toAmbient (ρ x.1, x.2)) (ρ u.1, u.2, 0), 0) := by
  subst hp
  have hψe : ∀ᶠ e in 𝓝 x.toAmbient, ContDiffAt ℝ ∞ ψ (HasEquationOver.ambientMap 3 l ρ e) :=
    (HasEquationOver.ambientMap 3 l ρ).continuous.continuousAt.eventually hψ
  have hQs : ∀ᶠ e in 𝓝 x.toAmbient, ContDiffAt ℝ ∞ (relationMap ρ ε ψ) e :=
    hψe.mono fun e he => (ε.contDiff.contDiffAt.comp e contDiffAt_fst).prodMk
      ((he.comp e (HasEquationOver.ambientMap 3 l ρ).contDiff.contDiffAt).prodMk
        (contDiffAt_snd.comp e contDiffAt_snd))
  have hder : ∀ u : (Fin r' → ℝ) × (Fin 3 → ℝ),
      fderiv ℝ (H ∘ relationMap ρ ε ψ) x.toAmbient (u.1, u.2, 0) =
        fderiv ℝ H (relationMap ρ ε ψ x.toAmbient)
          (ε u.1, fderiv ℝ ψ (Total.toAmbient (ρ x.1, x.2)) (ρ u.1, u.2, 0), 0) := fun u => by
    have h₁ : HasFDerivAt H (fderiv ℝ H (relationMap ρ ε ψ x.toAmbient))
        (relationMap ρ ε ψ x.toAmbient) :=
      (hH.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h₂ := h₁.comp x.toAmbient (hQs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [h₂.fderiv, ContinuousLinearMap.comp_apply, fderiv_relationMap hψ.self_of_nhds]
  have hlift : ∀ (v : verticalSpace σ.M (ρ x.1, x.2)) y', ∃ y, (ρ y, v.1.2) ∈
      verticalSpace σ.M (ρ x.1, x.2) ∧ fderiv ℝ (H ∘ relationMap ρ ε ψ) x.toAmbient (y, v.1.2, 0) =
        fderiv ℝ H (relationMap ρ ε ψ x.toAmbient)
          (y', fderiv ℝ ψ (Total.toAmbient (ρ x.1, x.2)) (v.1.1, v.1.2, 0), 0) := fun v y' => by
    obtain ⟨y, hy⟩ := hρε.2 (v.1.1, y')
    obtain ⟨hy₁, rfl⟩ := Prod.ext_iff.1 hy
    have hy₂ : ρ y = v.1.1 := hy₁
    exact ⟨y, hy₂ ▸ v.2, (hder (y, v.1.2)).trans (by rw [hy₂])⟩
  refine ⟨⟨?_, ?_, fun w => ?_, fun i j h₁ h₂ w => ?_⟩, hder⟩
  · filter_upwards [hQs.self_of_nhds.continuousAt.eventually hH.smooth, hQs] with e he he'
    exact he.comp e he'
  · filter_upwards [(continuousAt_read hψ.self_of_nhds).eventually hH.mem_iff, hloc] with y hy hy'
    exact ⟨fun hm => ⟨hN y hm, hy.1 ((hy' (hN y hm)).1 hm)⟩, fun hm => (hy' hm.1).2 (hy.2 hm.2)⟩
  · obtain ⟨v, y', hw⟩ := htr w
    obtain ⟨y, hv, hy⟩ := hlift v y'
    exact ⟨(y, v.1.2), hv, hy.trans hw⟩
  · obtain ⟨v, y', hv2, hw⟩ := hcut i ⟨j, h₁, h₂⟩ w
    obtain ⟨y, hv, hy⟩ := hlift v y'
    exact ⟨(y, v.1.2), hv, hv2, hy.trans hw⟩

/-- Every triple is the framed value of a vertical vector. -/
theorem exists_framedValue_eq (x : σ.M) (c : Fin 3 → ℝ) : ∃ v, framedValue σ x v = c :=
  ⟨(σ.triv x).symm (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin 3)),
    congrArg (WithLp.ofLp (p := 2)) ((σ.triv x).apply_symm_apply _)⟩

/-- In the tube every vector that is horizontal over the intervals, and elsewhere every vector, is
the image of a vertical vector under the derivative of the picture. -/
theorem exists_vertical (h : IsPicture J θ σ.I σ.graphInf P) {x : Total r 3 l}
    {u : (Fin 3 → ℝ) × C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)} (hz : (x.toInf, u) ∈ P)
    (hx : x ∈ σ.M) {Q : (Fin 3 → ℝ) → Prop} (hQ : ∃ y, Q y)
    (hslab : J.InSlab 2 (u.1, ExtSimplex.map θ x.2.2) → ∃ y : Fin 3 → ℝ, y 2 = 0 ∧ Q y) :
    ∃ v, Q (u.2 0 *ᵥ framedValue σ ⟨x, hx⟩ v) := by
  by_cases hdet : (u.2 0).det = 0
  · obtain ⟨hs, h2⟩ := h.singular _ hz hdet
    obtain ⟨y, hy2, hy⟩ := hslab hs
    obtain ⟨c, h0, h1⟩ := h.submersion _ hz y
    obtain ⟨v, rfl⟩ := exists_framedValue_eq ⟨x, hx⟩ c
    refine ⟨v, ?_⟩
    convert hy using 1
    ext i
    fin_cases i
    exacts [h0, h1, (h2 _).trans hy2.symm]
  · obtain ⟨y, hy⟩ := hQ
    obtain ⟨c, rfl⟩ := TubeMap.exists_mulVec_eq hdet y
    obtain ⟨v, rfl⟩ := exists_framedValue_eq ⟨x, hx⟩ c
    exact ⟨v, hy⟩

/-- Along a cut every vector that is horizontal in the cell is the image of a vertical vector along
the cut under the derivative of the picture. -/
theorem exists_vertical_cut (h : IsPicture J θ σ.I σ.graphInf P) {x : Total r 3 l}
    {u : (Fin 3 → ℝ) × C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)} (hz : (x.toInf, u) ∈ P)
    (hx : x ∈ σ.M) (hcut : InCut σ.I 2 x.toInf) {y : Fin 3 → ℝ} (hy : y 2 = 0) :
    ∃ v : verticalSpace σ.M x, v.1.2 2 = 0 ∧ u.2 0 *ᵥ framedValue σ ⟨x, hx⟩ v = y := by
  obtain ⟨-, h₂, h₃⟩ := h.cut _ hz hcut
  obtain ⟨w, ⟨q, rfl⟩, hqx, hq2, h0, h1⟩ := h₃ y
  have hq : q.1.1 = x := Total.toInf_injective hqx
  obtain ⟨⟨q₁, q₂⟩, hq₁, hq₂⟩ := q
  obtain rfl : q₁ = x := hq
  refine ⟨⟨q₂, hq₂⟩, hq2, ?_⟩
  have hlast := h₂ _ ⟨⟨(q₁, q₂), hq₁, hq₂⟩, rfl⟩ rfl hq2
  ext i
  fin_cases i
  exacts [h0, h1, hlast.trans hy.symm]

/-- Near a point over the tube the product consists of the points whose position is related to the
image, given by a smooth function. -/
theorem exists_eventually_mem_iff (h : IsPicture J θ σ.I σ.graphInf P) {x : Total r' 3 l}
    {u : (Fin 3 → ℝ) × C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)}
    (hz : (Total.toInf (ρ x.1, x.2), u) ∈ P) (hx : (ρ x.1, x.2) ∈ σ.M) :
    ∃ ψ : Ambient r 3 l → Fin 3 → ℝ,
      (∀ᶠ e in 𝓝 (Total.toAmbient (ρ x.1, x.2)), ContDiffAt ℝ ∞ ψ e) ∧
      ψ (Total.toAmbient (ρ x.1, x.2)) = u.1 ∧
      (∀ᶠ y in 𝓝 x, (ρ y.1, y.2) ∈ σ.M → (y ∈ pictureProduct σ P ρ ε C E ↔
        (ε y.1, ψ (Total.toAmbient (ρ y.1, y.2)), y.2.2) ∈ E)) ∧
      ∀ v : verticalSpace σ.M (ρ x.1, x.2), fderiv ℝ ψ (Total.toAmbient (ρ x.1, x.2))
        (v.1.1, v.1.2, 0) = u.2 0 *ᵥ framedValue σ ⟨_, hx⟩ v := by
  obtain ⟨ψ, hψ, hloc, hd⟩ := h.exists_extension hz
  refine ⟨ψ, hψ, ?_, ?_, hd hx⟩
  · obtain ⟨A, hA⟩ := hloc.self_of_nhds hx
    exact (congrArg Prod.fst ((hA u).1 hz)).symm
  · filter_upwards [(continuous_read (ρ := ρ)).continuousAt.eventually hloc] with y hy hyM
    obtain ⟨A, hA⟩ := hy hyM
    refine ⟨fun hm => ?_, fun hE => ⟨hyM, _, Or.inl ⟨A, (hA _).2 rfl⟩, hE⟩⟩
    obtain ⟨-, q, ⟨B, hB⟩ | ⟨hn, -⟩, hE⟩ := hm
    · obtain rfl := congrArg Prod.fst ((hA _).1 hB)
      exact hE
    · exact absurd ((hA _).2 rfl) (hn _)

/-- Near a point off the tube the images are outside of the core. -/
theorem eventually_notMem_core (h : IsPicture J θ σ.I σ.graphInf P)
    (hE : IsPictureRelation J θ C E b) {x : Total r' 3 l} (hx : (ρ x.1, x.2) ∈ σ.M)
    (hz : ∀ u, (Total.toInf (ρ x.1, x.2), u) ∉ P) :
    ∀ᶠ y in 𝓝 x, ∀ q, IsImageOutside P C (Total.toInf (ρ y.1, y.2)) q → q ∉ C := by
  have hxs : Total.toInf (ρ x.1, x.2) ∈ FramedGraph.support σ.graphInf := by
    rw [show FramedGraph.support σ.graphInf = Total.toInf '' σ.M from σ.image_graphInf]
    exact Set.mem_image_of_mem _ hx
  filter_upwards [(continuous_toInf.comp (continuous_read (ρ := ρ))).continuousAt.eventually
    (h.collapse _ hxs (fun z hzP hzx => hz z.2 (hzx ▸ hzP)) {y | y.1 ∉ C}
      (hE.isClosed_core.isOpen_compl.preimage continuous_fst) hE.core)] with y hy q hq
  exact hq.elim (fun ⟨B, hB⟩ => hy _ hB rfl) fun hq => hq.2

/-- Near a point off the tube the product consists of the points whose position is related to a
point outside of the core. -/
theorem eventually_mem_iff_off (h : IsPicture J θ σ.I σ.graphInf P)
    (hE : IsPictureRelation J θ C E b) {x : Total r' 3 l} (hx : (ρ x.1, x.2) ∈ σ.M)
    (hz : ∀ u, (Total.toInf (ρ x.1, x.2), u) ∉ P) {q : Fin 3 → ℝ} (hq : q ∉ C) :
    ∀ᶠ y in 𝓝 x, (ρ y.1, y.2) ∈ σ.M →
      (y ∈ pictureProduct σ P ρ ε C E ↔ (ε y.1, q, y.2.2) ∈ E) := by
  filter_upwards [eventually_notMem_core h hE hx hz] with y hy hyM
  refine ⟨fun ⟨_, q', hq', hm⟩ => hE.constant _ hm (hy q' hq') q hq, fun hm => ⟨hyM, ?_⟩⟩
  by_cases hex : ∃ u, (Total.toInf (ρ y.1, y.2), u) ∈ P
  · obtain ⟨u, hu⟩ := hex
    exact ⟨u.1, Or.inl ⟨u.2, hu⟩, hE.constant _ hm hq _ (hy _ (Or.inl ⟨u.2, hu⟩))⟩
  · exact ⟨q, Or.inr ⟨not_exists.1 hex, hq⟩, hm⟩

/-- In the tube the product is given by the equation of the relation at the image. -/
theorem exists_hasEquationOver (h : IsPicture J θ σ.I σ.graphInf P)
    (hρε : Function.Bijective fun y => (ρ y, ε y)) {x : Total r' 3 l}
    {u : (Fin 3 → ℝ) × C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)}
    (hz : (Total.toInf (ρ x.1, x.2), u) ∈ P) (hx : (ρ x.1, x.2) ∈ σ.M)
    {H : Ambient a 3 l → Fin b → ℝ} (hH : IsRelationAt J θ E H (ε x.1, u.1, x.2.2)) :
    ∃ H' : Ambient r' 3 l → Fin b → ℝ,
      HasEquationOver σ.toPBordSimplex ρ (pictureProduct σ P ρ ε C E) H' x ∧
      ∀ (v : (Fin r' → ℝ) × (Fin 3 → ℝ)) (hv : (ρ v.1, v.2) ∈ verticalSpace σ.M (ρ x.1, x.2)),
        fderiv ℝ H' x.toAmbient (v.1, v.2, 0) =
          fderiv ℝ H (Total.toAmbient (ε x.1, u.1, x.2.2))
            (ε v.1, u.2 0 *ᵥ framedValue σ ⟨_, hx⟩ ⟨_, hv⟩, 0) := by
  obtain ⟨ψ, hψ, hψx, hloc, hd⟩ := exists_eventually_mem_iff (ε := ε) (C := C) (E := E) h hz hx
  refine (hasEquationOver_comp hρε hψ (fun y hy => hy.1) hloc (by rw [hψx]) hH
    (fun w => ?_) fun i hi w => ?_).elim fun h₁ h₂ =>
      ⟨_, h₁, fun v hv => (h₂ v).trans (by rw [← hd ⟨_, hv⟩])⟩
  · obtain ⟨v, y, hw⟩ := exists_vertical h hz hx
      (Q := fun q => ∃ y, fderiv ℝ H (Total.toAmbient (ε x.1, u.1, x.2.2)) (y, q, 0) = w)
      ((hH.surjective w).elim fun u' hu' => ⟨u'.2, u'.1, hu'⟩)
      fun hs => (hH.slab hs w).elim fun u' hu' => ⟨u'.2, hu'.1, u'.1, hu'.2⟩
    exact ⟨v, y, by rw [hd]; exact hw⟩
  · obtain rfl : i = 2 := by
      have := h.avoids _ hz
      fin_cases i
      exacts [absurd hi this.1, absurd hi this.2, rfl]
    obtain ⟨⟨y, q⟩, hq2, hw⟩ := hH.slab (h.cut _ hz hi).1 w
    obtain ⟨v, hv2, rfl⟩ := exists_vertical_cut h hz hx hi hq2
    refine ⟨v, y, fun j hj => ?_, by rw [hd]; exact hw⟩
    obtain rfl : j = 2 := le_antisymm (Fin.le_last j) hj
    exact hv2

/-- Outside of the core the derivative of the equation of a relation does not see the directions of
space. -/
theorem fderiv_eq_zero_of_notMem (hE : IsPictureRelation J θ C E b) {p : Total a 3 l} (hp : p ∈ E)
    (hpC : p.2.1 ∉ C) {H : Ambient a 3 l → Fin b → ℝ} (hH : IsRelationAt J θ E H p)
    (u : Fin 3 → ℝ) : fderiv ℝ H p.toAmbient (0, u, 0) = 0 := by
  refine fderiv_apply_eq_of_hasDerivAt_line
    (hH.smooth.self_of_nhds.differentiableAt (by simp)) ?_
  have hc : Continuous fun s : ℝ => ((p.1, p.2.1 + s • u, p.2.2) : Total a 3 l) := by fun_prop
  have h0 : ((p.1, p.2.1 + (0 : ℝ) • u, p.2.2) : Total a 3 l) = p := by simp
  have h₁ := (hc.continuousAt (x := (0 : ℝ))).eventually (h0.symm ▸ hH.mem_iff)
  have h₂ : ∀ᶠ s : ℝ in 𝓝 0, p.2.1 + s • u ∉ C :=
    (by fun_prop : Continuous fun s : ℝ => p.2.1 + s • u).continuousAt.eventually
      (hE.isClosed_core.isOpen_compl.mem_nhds (by simpa using hpC))
  refine (hasDerivAt_const (0 : ℝ) (0 : Fin b → ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [h₁, h₂] with s hs hs'
  have := hs.1 (hE.constant p hp hpC _ hs')
  rw [← this]
  congr 1
  simp [Total.toAmbient]

/-- Off the tube the product is given by the equation of the relation at a point outside of the
core. -/
theorem exists_hasEquationOver_off (h : IsPicture J θ σ.I σ.graphInf P)
    (hE : IsPictureRelation J θ C E b) (hρε : Function.Bijective fun y => (ρ y, ε y))
    {x : Total r' 3 l} (hx : (ρ x.1, x.2) ∈ σ.M) (hz : ∀ u, (Total.toInf (ρ x.1, x.2), u) ∉ P)
    {q : Fin 3 → ℝ} (hq : q ∉ C) (hm : (ε x.1, q, x.2.2) ∈ E) {H : Ambient a 3 l → Fin b → ℝ}
    (hH : IsRelationAt J θ E H (ε x.1, q, x.2.2)) :
    ∃ H' : Ambient r' 3 l → Fin b → ℝ,
      HasEquationOver σ.toPBordSimplex ρ (pictureProduct σ P ρ ε C E) H' x ∧
      ∀ v : (Fin r' → ℝ) × (Fin 3 → ℝ), fderiv ℝ H' x.toAmbient (v.1, v.2, 0) =
        fderiv ℝ H (Total.toAmbient (ε x.1, q, x.2.2)) (ε v.1, 0, 0) := by
  have hd : ∀ (e : Ambient r 3 l) v, fderiv ℝ (fun _ : Ambient r 3 l => q) e v = 0 := by simp
  have htr : ∀ w, ∃ y, fderiv ℝ H (Total.toAmbient (ε x.1, q, x.2.2)) (y, 0, 0) = w := fun w => by
    obtain ⟨u, rfl⟩ := hH.surjective w
    refine ⟨u.1, ?_⟩
    rw [show ((u.1, u.2, 0) : Ambient a 3 l) = (u.1, 0, 0) + (0, u.2, 0) by simp, map_add,
      fderiv_eq_zero_of_notMem hE hm hq hH, add_zero]
  obtain ⟨h₁, h₂⟩ := hasEquationOver_comp (ψ := fun _ => q) hρε
    (Filter.Eventually.of_forall fun _ => contDiffAt_const) (fun y hy => hy.1)
    (eventually_mem_iff_off (ε := ε) h hE hx hz hq) rfl hH
    (fun w => (htr w).elim fun y hy => ⟨0, y, by rw [hd]; exact hy⟩)
    fun i _ w => (htr w).elim fun y hy => ⟨0, y, fun _ _ => rfl, by rw [hd]; exact hy⟩
  exact ⟨_, h₁, fun v => (h₂ v).trans (by rw [hd])⟩

/-- The positions of the product are bounded. -/
theorem isBounded_pictureProduct (hE : IsPictureRelation J θ C E b)
    (hρε : Function.Bijective fun y => (ρ y, ε y)) :
    Bornology.IsBounded (Prod.fst '' pictureProduct σ P ρ ε C E) := by
  let L : (Fin r' → ℝ) ≃L[ℝ] (Fin r → ℝ) × (Fin a → ℝ) :=
    (LinearEquiv.ofBijective (ρ.prod ε).toLinearMap hρε).toContinuousLinearEquiv
  refine ((L.symm : _ →L[ℝ] _).lipschitz.isBounded_image (σ.isBounded.prod hE.bounded)).subset ?_
  rintro _ ⟨x, ⟨hx, q, -, hm⟩, rfl⟩
  exact ⟨L x.1, ⟨⟨_, hx, rfl⟩, ⟨_, hm, rfl⟩⟩, L.symm_apply_apply x.1⟩

/-- The product is closed over the box. -/
theorem mem_of_mem_closure (h : IsPicture J θ σ.I σ.graphInf P)
    (hE : IsPictureRelation J θ C E b) {x : Total r' 3 l}
    (hx : x ∈ closure (pictureProduct σ P ρ ε C E)) (hbox : x.2 ∈ boxFamily σ.I) :
    x ∈ pictureProduct σ P ρ ε C E := by
  have hM : (ρ x.1, x.2) ∈ σ.M :=
    σ.isClosed _ (map_mem_closure (f := fun y : Total r' 3 l => ((ρ y.1, y.2) : Total r 3 l))
      continuous_read hx fun y hy => hy.1) hbox
  have hfreq := mem_closure_iff_frequently.1 hx
  by_cases hex : ∃ u, (Total.toInf (ρ x.1, x.2), u) ∈ P
  · obtain ⟨u, hz⟩ := hex
    obtain ⟨ψ, hψ, -, hloc, -⟩ := exists_eventually_mem_iff (ε := ε) (C := C) (E := E) h hz hM
    refine (hloc.self_of_nhds hM).2 (hE.closed.closure_eq.le (mem_closure_iff_frequently.2
      ((continuousAt_read hψ.self_of_nhds).frequently ((hfreq.and_eventually hloc).mono ?_))))
    exact fun y hy => (hy.2 hy.1.1).1 hy.1
  · obtain ⟨y, ⟨-, q, hq, -⟩, hy⟩ :=
      (hfreq.and_eventually (eventually_notMem_core h hE hM (not_exists.1 hex))).exists
    have hloc := eventually_mem_iff_off (ε := ε) h hE hM (not_exists.1 hex) (hy q hq)
    have hc : Continuous fun y : Total r' 3 l => ((ε y.1, q, y.2.2) : Total a 3 l) := by fun_prop
    refine (hloc.self_of_nhds hM).2 (hE.closed.closure_eq.le (mem_closure_iff_frequently.2
      (hc.continuousAt.frequently ((hfreq.and_eventually hloc).mono ?_))))
    exact fun y hy => (hy.2 hy.1.1).1 hy.1

variable (hE : IsPictureRelation J θ C E b) (h : IsPicture J θ σ.I σ.graphInf P)
  (hρε : Function.Bijective fun y => (ρ y, ε y))

include hE h hρε in
/-- Near each of its points the product is given by equations. -/
theorem exists_equation {x : Total r' 3 l} (hx : x ∈ pictureProduct σ P ρ ε C E) :
    ∃ H' : Ambient r' 3 l → Fin b → ℝ,
      HasEquationOver σ.toPBordSimplex ρ (pictureProduct σ P ρ ε C E) H' x := by
  obtain ⟨hM, q, ⟨B, hB⟩ | ⟨hn, hq⟩, hm⟩ := hx <;> obtain ⟨H, hH⟩ := hE.equation _ hm
  exacts [(exists_hasEquationOver h hρε hB hM hH).imp fun _ h => h.1,
    (exists_hasEquationOver_off h hE hρε hM hn hq hm hH).imp fun _ h => h.1]

include hρε in
/-- The positions in `ℝ^r` are read by a map onto. -/
theorem surjective_read : Function.Surjective ρ :=
  fun v => (hρε.2 (v, 0)).imp fun _ hy => congrArg Prod.fst hy

include hρε in
/-- The number of the coordinates. -/
theorem eq_add : r' = r + a := by
  have := (LinearEquiv.ofBijective (ρ.prod ε).toLinearMap hρε).finrank_eq
  simpa only [Module.finrank_prod, Module.finrank_fin_fun] using this

/-- The product of a family of framed bordisms with a picture and a relation is a family. -/
def family {n : ℕ} (hn : n + b = 3 + a) : PBordSimplex r' n 3 k l :=
  σ.toPBordSimplex.ofEquations (surjective_read hρε) (by have := eq_add hρε; omega)
    (pictureProduct σ P ρ ε C E) (isBounded_pictureProduct hE hρε)
    (fun _ hx hbox => mem_of_mem_closure h hE hx hbox) fun _ hx => exists_equation hE h hρε hx

include hE h hρε in
/-- The vertical vectors of the product over the tube: a vertical vector of the family and a vector
of positions that is related to its image under the derivative of the picture. -/
theorem mem_verticalSpace_iff {n : ℕ} (hn : n + b = 3 + a) {x : Total r' 3 l}
    {u : (Fin 3 → ℝ) × C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)}
    (hz : (Total.toInf (ρ x.1, x.2), u) ∈ P) (hx : (ρ x.1, x.2) ∈ σ.M)
    (hm : (ε x.1, u.1, x.2.2) ∈ E) (v : (Fin r' → ℝ) × (Fin 3 → ℝ)) :
    v ∈ verticalSpace (pictureProduct σ P ρ ε C E) x ↔
      ∃ hv : (ρ v.1, v.2) ∈ verticalSpace σ.M (ρ x.1, x.2),
        (ε v.1, u.2 0 *ᵥ framedValue σ ⟨_, hx⟩ ⟨_, hv⟩) ∈ verticalSpace E (ε x.1, u.1, x.2.2) := by
  obtain ⟨H, hH⟩ := hE.equation _ hm
  obtain ⟨H', hH', hd⟩ := exists_hasEquationOver (C := C) h hρε hz hx hH
  rw [hH'.mem_verticalSpace_iff (n' := n) (surjective_read hρε) (by have := eq_add hρε; omega)
    ⟨hx, _, Or.inl ⟨_, hz⟩, hm⟩]
  simp only [hH.mem_verticalSpace_iff hm]
  exact ⟨fun hv => ⟨hv.1, hd v hv.1 ▸ hv.2⟩, fun ⟨hv, h0⟩ => ⟨hv, (hd v hv).trans h0⟩⟩

include hE h hρε in
/-- The vertical vectors of the product off the tube: a vertical vector of the family and a vector
of positions that is related to the zero vector at the points outside of the core. -/
theorem mem_verticalSpace_iff_off {n : ℕ} (hn : n + b = 3 + a) {x : Total r' 3 l}
    (hx : (ρ x.1, x.2) ∈ σ.M) (hz : ∀ u, (Total.toInf (ρ x.1, x.2), u) ∉ P) {q : Fin 3 → ℝ}
    (hq : q ∉ C) (hm : (ε x.1, q, x.2.2) ∈ E) (v : (Fin r' → ℝ) × (Fin 3 → ℝ)) :
    v ∈ verticalSpace (pictureProduct σ P ρ ε C E) x ↔
      (ρ v.1, v.2) ∈ verticalSpace σ.M (ρ x.1, x.2) ∧
        (ε v.1, 0) ∈ verticalSpace E (ε x.1, q, x.2.2) := by
  obtain ⟨H, hH⟩ := hE.equation _ hm
  obtain ⟨H', hH', hd⟩ := exists_hasEquationOver_off h hE hρε hx hz hq hm hH
  rw [hH'.mem_verticalSpace_iff (n' := n) (surjective_read hρε) (by have := eq_add hρε; omega)
    ⟨hx, q, Or.inr ⟨hz, hq⟩, hm⟩, hd, hH.mem_verticalSpace_iff hm]

end IsPictureRelation

end Supplements
