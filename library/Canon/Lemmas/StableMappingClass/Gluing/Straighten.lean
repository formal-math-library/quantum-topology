/-
Families of diffeomorphisms made the identity near the boundary.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CollarConj
import Canon.Lemmas.Manifold.Orientation.CollarSupport
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.StableMappingClass.Gluing.Extend
import Canon.Lemmas.StableMappingClass.Gluing.GermFamily

/-!
# Straightening families near the boundary

Let `F θ`, `θ` on the circle, be a smooth family of diffeomorphisms of a compact surface which fix
the boundary.  Its germ along a collar extends to a family of diffeomorphisms supported in the
collar, so composing with the inverse of that family gives a smooth family of diffeomorphisms
which are the identity near the boundary, unchanged at finitely many parameters at which they
already are.

## Main results

* `StableMappingClass.exists_nearFixing_circleFamily`: the straightened family.
* `StableMappingClass.exists_nearFixing_isotopy`: isotopic diffeomorphisms which are the identity
  near the boundary are isotopic through such diffeomorphisms.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace StableMappingClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The diffeomorphism at a level of a level-preserving diffeomorphism of `S × Circle`. -/
def levelDiffeo (D : (S × Circle) ≃ₘ^∞⟮(𝓡∂ 2).prod (𝓡 1), (𝓡∂ 2).prod (𝓡 1)⟯ (S × Circle))
    (hD : ∀ w, (D w).2 = w.2) (θ : Circle) : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S where
  toFun p := (D (p, θ)).1
  invFun p := (D.symm (p, θ)).1
  left_inv p := by
    have h : ((D (p, θ)).1, θ) = D (p, θ) := Prod.ext rfl (hD (p, θ)).symm
    show (D.symm ((D (p, θ)).1, θ)).1 = p
    rw [h, D.symm_apply_apply]
  right_inv p := by
    have h : ((D.symm (p, θ)).1, θ) = D.symm (p, θ) := Prod.ext rfl (by
      show θ = (D.symm (p, θ)).2
      rw [← hD (D.symm (p, θ)), D.apply_symm_apply])
    show (D ((D.symm (p, θ)).1, θ)).1 = p
    rw [h, D.apply_symm_apply]
  contMDiff_toFun := contMDiff_fst.comp (D.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  contMDiff_invFun :=
    contMDiff_fst.comp (D.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))

open Classical in
/-- The self-map `Φ` read in an injective chart `c`, where that is possible. -/
def chartRead {A W : Type*} (c : A → W) (Φ : W → W) (q : A) : A :=
  if h : ∃ q', c q' = Φ (c q) then h.choose else q

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The defining property of the map read in a chart. -/
theorem apply_chartRead {A W : Type*} {c : A → W} {Φ : W → W} {q : A}
    (h : Φ (c q) ∈ range c) : c (chartRead c Φ q) = Φ (c q) := by
  have h' : ∃ q', c q' = Φ (c q) := h
  rw [chartRead, dif_pos h']
  exact h'.choose_spec

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Mutually inverse maps read as mutually inverse maps. -/
theorem chartRead_chartRead {A W : Type*} {c : A → W} (hc : Injective c) {Φ Φ' : W → W}
    (hΦ : ∀ w, Φ' (Φ w) = w) {q : A} (h : Φ (c q) ∈ range c) :
    chartRead c Φ' (chartRead c Φ q) = q := by
  refine hc ?_
  have h1 : Φ' (c (chartRead c Φ q)) = c q := by rw [apply_chartRead h, hΦ]
  rw [apply_chartRead (c := c) (Φ := Φ') (q := chartRead c Φ q) (h1.symm ▸ mem_range_self q), h1]

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B]
  [IsManifold (𝓡 1) ∞ B]

/-- The collar of `S × Circle` made from a collar of `S`. -/
def circleCollar (c : EuclideanHalfSpace 1 × B → S)
    (q : EuclideanHalfSpace 1 × (B × Circle)) : S × Circle :=
  (c (q.1, q.2.1), q.2.2)

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 1) ∞ B] in
/-- The collar of the product is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circleCollar {c : EuclideanHalfSpace 1 × B → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) ((𝓡∂ 2).prod (𝓡 1)) ∞
      (circleCollar c) := by
  intro q
  let a := (Diffeomorph.prodAssoc (𝓡∂ 1) (𝓡 1) (𝓡 1) (EuclideanHalfSpace 1) B Circle ∞).symm
  have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1)))
      (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 1)) ∞ a q := a.isLocalDiffeomorph q
  have h2 : IsLocalDiffeomorphAt (((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 1)) ∞
      (Prod.map c id) (a q) :=
    hc.prodMap
      (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph (a q)
  exact IsLocalDiffeomorphAt.comp ((𝓡∂ 2).prod (𝓡 1)) (S × Circle) h1 h2

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 1) ∞ B] in
/-- A diffeomorphism read in an injective local diffeomorphism is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_chartRead {c : EuclideanHalfSpace 1 × B → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    (Φ : (S × Circle) ≃ₘ^∞⟮(𝓡∂ 2).prod (𝓡 1), (𝓡∂ 2).prod (𝓡 1)⟯ (S × Circle))
    {q : EuclideanHalfSpace 1 × (B × Circle)}
    (hq : Φ (circleCollar c q) ∈ range (circleCollar c)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1)))
      ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) ∞ (chartRead (circleCollar c) Φ) q := by
  have hc' := isLocalDiffeomorph_circleCollar hc
  have hinj' : Injective (circleCollar c) := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj (hinj h1)
    exact Prod.ext h3 (Prod.ext h4 h2)
  let li := (hc' (chartRead (circleCollar c) Φ q)).localInverse
  have hli := (hc' (chartRead (circleCollar c) Φ q)).localInverse_isLocalDiffeomorphAt
  rw [apply_chartRead hq] at hli
  have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) ((𝓡∂ 2).prod (𝓡 1)) ∞
      (Φ ∘ circleCollar c) q :=
    IsLocalDiffeomorphAt.comp ((𝓡∂ 2).prod (𝓡 1)) (S × Circle) (hc' q) (Φ.isLocalDiffeomorph _)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp
    ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) (EuclideanHalfSpace 1 × (B × Circle)) h1 (g := li) hli) ?_
  have hmem : Φ (circleCollar c q) ∈ li.source := by
    rw [← apply_chartRead hq]
    exact (hc' _).localInverse_mem_source
  filter_upwards [(Φ.continuous.comp hc'.contMDiff.continuous).continuousAt.preimage_mem_nhds
    (li.open_source.mem_nhds hmem)] with y hy
  have hy' : circleCollar c (li (Φ (circleCollar c y))) = Φ (circleCollar c y) :=
    (hc' _).localInverse_right_inv hy
  exact (hinj' ((apply_chartRead ⟨_, hy'⟩).trans hy'.symm)).symm

variable [T2Space S] [CompactSpace S] [T2Space B] [CompactSpace B]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- Straightening, relative to a given collar. -/
theorem exists_nearFixing_circleFamily_of_collar {c : EuclideanHalfSpace 1 × B → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    (hc0 : ∀ y, c (halfLineMk 0, y) ∈ (𝓡∂ 2).boundary S)
    (hcb : ∀ b ∈ (𝓡∂ 2).boundary S, ∃ y, c (halfLineMk 0, y) = b)
    (F : Circle → Surface.diffeoGroup o (∅ : Set S))
    (hF : ContMDiff ((𝓡∂ 2).prod (𝓡 1)) (𝓡∂ 2) ∞ fun w : S × Circle => (F w.2 : S ≃ₜ S) w.1)
    {Θ₀ : Set Circle} (hΘ₀ : Θ₀.Finite) (hFΘ : ∀ θ ∈ Θ₀, (F θ : S ≃ₜ S) ∈ nearFixing o) :
    ∃ K : Circle → nearFixing o,
      ContMDiff ((𝓡∂ 2).prod (𝓡 1)) (𝓡∂ 2) ∞ (fun w : S × Circle => (K w.2 : S ≃ₜ S) w.1) ∧
      (∀ b ∈ (𝓡∂ 2).boundary S, ∀ θ, ∀ᶠ w in 𝓝 ((b, θ) : S × Circle),
        (K w.2 : S ≃ₜ S) w.1 = w.1) ∧
      ∀ θ ∈ Θ₀, (K θ : S ≃ₜ S) = F θ := by
  -- the family as a diffeomorphism of the product
  let ψ : S × Circle → S × Circle := fun w => ((F w.2 : S ≃ₜ S) w.1, w.2)
  have hψ : ContMDiff ((𝓡∂ 2).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 1)) ∞ ψ := hF.prodMk contMDiff_snd
  obtain ⟨Ψ, hΨ⟩ := exists_diffeomorph_eq_of_isClosedMap hψ
    ⟨fun w w' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [← h2] at h1
      exact Prod.ext ((F w.2 : S ≃ₜ S).injective h1) h2,
    fun w => ⟨((F w.2 : S ≃ₜ S).symm w.1, w.2), by simp [ψ]⟩⟩ hψ.continuous.isClosedMap (by
      rintro ⟨p, θ⟩
      refine bijective_mfderiv_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
      have hd : MDifferentiableAt ((𝓡∂ 2).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 1)) ψ (p, θ) :=
        (hψ _).mdifferentiableAt (by simp)
      have h2 : v.2 = 0 := by
        have h := mfderiv_comp (p, θ) mdifferentiableAt_snd hd (g := Prod.snd)
        rw [show (Prod.snd ∘ ψ) = (Prod.snd : S × Circle → Circle) from rfl, mfderiv_snd,
          mfderiv_snd] at h
        have h' := DFunLike.congr_fun h v
        change v.2 = (mfderiv ((𝓡∂ 2).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 1)) ψ (p, θ) v).2 at h'
        rw [hv] at h'
        exact h'
      have h1 : mfderiv (𝓡∂ 2) (𝓡∂ 2) (F θ : S ≃ₜ S) p v.1 = 0 := by
        have hj : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) (fun x : S => (x, θ)) p :=
          mdifferentiableAt_id.prodMk mdifferentiableAt_const
        have h := mfderiv_comp p (mdifferentiableAt_fst.comp _ hd) hj
        rw [show (Prod.fst ∘ ψ) ∘ (fun x : S => (x, θ)) = ⇑(F θ : S ≃ₜ S) from rfl,
          mfderiv_comp (p, θ) mdifferentiableAt_fst hd, mfderiv_fst, mfderiv_prod_left] at h
        rw [h]
        have hv' : ((v.1, 0) : TangentSpace ((𝓡∂ 2).prod (𝓡 1)) (p, θ)) = v :=
          Prod.ext rfl h2.symm
        show (mfderiv ((𝓡∂ 2).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 1)) ψ (p, θ) (v.1, 0)).1 = 0
        rw [hv', hv]
        rfl
      obtain ⟨A, hA, -⟩ := (F θ).2.1.1.2.2 p
      exact Prod.ext (A.injective ((hA _).trans (h1.trans (map_zero A).symm))) h2)
  have hΨfix : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ θ, Ψ (b, θ) = (b, θ) := fun b hb θ => by
    rw [hΨ]
    exact Prod.ext ((F θ).2.1.2 b hb) rfl
  have hc' := isLocalDiffeomorph_circleCollar hc
  have hinj' : Injective (circleCollar c) := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj (hinj h1)
    exact Prod.ext h3 (Prod.ext h4 h2)
  have hopen : IsOpen (range (circleCollar c)) := hc'.isOpenMap.isOpen_range
  -- the germ
  set U := (Ψ ∘ circleCollar c) ⁻¹' range (circleCollar c) with hU
  set V := (Ψ.symm ∘ circleCollar c) ⁻¹' range (circleCollar c) with hV
  have hUo : IsOpen U := hopen.preimage (Ψ.continuous.comp hc'.contMDiff.continuous)
  have hVo : IsOpen V := hopen.preimage (Ψ.symm.continuous.comp hc'.contMDiff.continuous)
  have hbot : ∀ x, Ψ (circleCollar c (halfLineMk 0, x)) = circleCollar c (halfLineMk 0, x) :=
    fun x => hΨfix _ (hc0 _) _
  have hU0 : ∀ x, (halfLineMk 0, x) ∈ U := fun x => ⟨_, (hbot x).symm⟩
  have hV0 : ∀ x, (halfLineMk 0, x) ∈ V := fun x => by
    refine ⟨(halfLineMk 0, x), ?_⟩
    show circleCollar c (halfLineMk 0, x) = Ψ.symm (circleCollar c (halfLineMk 0, x))
    conv_rhs => rw [← hbot x]
    exact (Ψ.symm_apply_apply _).symm
  set g := chartRead (circleCollar c) Ψ with hg
  have hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x) := fun x =>
    hinj' ((apply_chartRead (hU0 x)).trans (hbot x))
  have hπ : ∀ p ∈ U, (g p).2.2 = p.2.2 := fun p hp => by
    have h := congrArg Prod.snd (apply_chartRead (Φ := Ψ) (q := p) hp)
    change (g p).2.2 = (Ψ (circleCollar c p)).2 at h
    rw [hΨ] at h
    exact h
  -- finitely many levels at which the family is already straight
  obtain ⟨δ, hδ, hδO⟩ := exists_forall_halfLineCoord_lt_mem
    (O := ⋂ θ ∈ Θ₀, interior {q : EuclideanHalfSpace 1 × B | (F θ : S ≃ₜ S) (c q) = c q})
    (hΘ₀.isOpen_biInter fun _ _ => isOpen_interior) (fun y => mem_iInter₂.2 fun θ hθ =>
      mem_interior_iff_mem_nhds.2 (hc.contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((hFΘ θ hθ).2 _ (hc0 y))))
  have hB : ∀ p : EuclideanHalfSpace 1 × (B × Circle), p.2 ∈ Prod.snd ⁻¹' Θ₀ →
      halfLineCoord p.1 < δ → g p = p := by
    intro p hp hpδ
    have h := interior_subset (mem_iInter₂.1 (hδO (p.1, p.2.1) hpδ) p.2.2 hp)
    have h' : Ψ (circleCollar c p) = circleCollar c p := by
      rw [hΨ]
      exact Prod.ext h rfl
    exact hinj' ((apply_chartRead ⟨p, h'.symm⟩).trans h')
  obtain ⟨Γ, ε, R, hε, hΓg, hΓR, hΓB, hΓπ⟩ := exists_diffeomorph_eq_germ_preserving
    (g := g) (h := chartRead (circleCollar c) Ψ.symm) hUo hVo hU0 hV0
    (fun p hp => chartRead_chartRead hinj' Ψ.symm_apply_apply hp)
    (fun p hp => chartRead_chartRead hinj' Ψ.apply_symm_apply hp)
    (fun p hp => isLocalDiffeomorphAt_chartRead hc hinj Ψ hp)
    (fun p hp => isLocalDiffeomorphAt_chartRead hc hinj Ψ.symm hp) hg0 hδ hB Prod.snd hπ
  -- the family supported in the collar
  have hΓR' : ∀ q, R ≤ halfLineCoord q.1 → Γ.symm q = q := fun q hq => by
    conv_lhs => rw [← hΓR q hq]
    exact Γ.symm_apply_apply q
  let D := collarConjDiffeomorph hc' hinj' Γ.contMDiff Γ.symm.contMDiff hΓR hΓR'
    Γ.apply_symm_apply Γ.symm_apply_apply
  have hDc : ∀ q, D (circleCollar c q) = circleCollar c (Γ q) := fun q =>
    collarConj_apply hinj' _ q
  have hDout : ∀ w, w ∉ circleCollar c '' {q | halfLineCoord q.1 ≤ R} → D w = w := fun w hw =>
    collarConj_of_notMem_image hinj' hΓR hw
  have hDsnd : ∀ w, (D w).2 = w.2 := fun w => by
    by_cases hw : w ∈ range (circleCollar c)
    · obtain ⟨q, rfl⟩ := hw
      rw [hDc]
      exact hΓπ q
    · rw [hDout w fun h => hw (image_subset_range _ _ h)]
  have hDor : ∀ θ, o.Preserves o (levelDiffeo D hDsnd θ) := fun θ => by
    refine Orientation.preserves_of_eq_id_off_collar o (n := ∞) (by simp)
      (levelDiffeo D hDsnd θ).isLocalDiffeomorph hc.contMDiff.continuous hinj (r := R) ?_
    intro y hy
    show (D (y, θ)).1 = y
    rw [hDout]
    rintro ⟨q, hq, h⟩
    exact hy ⟨(q.1, q.2.1), hq, congrArg Prod.fst h⟩
  -- the straightened family
  let E := Ψ.trans D.symm
  have hEnear : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ θ, ∀ᶠ w in 𝓝 ((b, θ) : S × Circle), E w = w := by
    intro b hb θ
    obtain ⟨y, rfl⟩ := hcb b hb
    have hO : IsOpen (U ∩ {q | halfLineCoord q.1 < ε}) :=
      hUo.inter (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
    filter_upwards [(hc'.isOpenMap _ hO).mem_nhds ⟨(halfLineMk 0, (y, θ)),
      ⟨hU0 _, by simpa [halfLineCoord_mk_of_nonneg le_rfl] using hε⟩, rfl⟩] with w hw
    obtain ⟨q, ⟨hqU, hqε⟩, rfl⟩ := hw
    show D.symm (Ψ (circleCollar c q)) = circleCollar c q
    rw [← apply_chartRead hqU, show chartRead (circleCollar c) Ψ q = Γ q from (hΓg q hqε).symm,
      ← hDc, D.symm_apply_apply]
  have hEsnd : ∀ w, (E w).2 = w.2 := fun w => by
    show (D.symm (Ψ w)).2 = w.2
    rw [← hDsnd (D.symm (Ψ w)), D.apply_symm_apply, hΨ]
  have hmem : ∀ θ, (levelDiffeo E hEsnd θ).toHomeomorph ∈ nearFixing o := fun θ => by
    have hnear : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ p in 𝓝 b, (E (p, θ)).1 = p := fun b hb => by
      have hcont : ContinuousAt (fun p : S => (p, θ)) b :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [hcont.preimage_mem_nhds (hEnear b hb θ)] with p hp
      exact congrArg Prod.fst hp
    have hor : o.Preserves o (levelDiffeo E hEsnd θ) := by
      intro p
      have hfun : ⇑(levelDiffeo E hEsnd θ) =
          ⇑(levelDiffeo D hDsnd θ).symm ∘ ⇑(F θ : S ≃ₜ S) := funext fun x => by
        show (D.symm (Ψ (x, θ))).1 = (D.symm ((F θ : S ≃ₜ S) x, θ)).1
        rw [hΨ]
      rw [hfun]
      exact Orientation.PreservesAt.comp (f := ⇑(F θ : S ≃ₜ S))
        ((hDor θ).of_inverse (levelDiffeo D hDsnd θ).apply_symm_apply
          ((levelDiffeo D hDsnd θ).contMDiff.mdifferentiable (by simp))
          ((levelDiffeo D hDsnd θ).symm.contMDiff.mdifferentiable (by simp)) _)
        ((F θ).2.1.1.2.2 p)
        ((levelDiffeo D hDsnd θ).symm.contMDiff.mdifferentiable (by simp) _)
        (((F θ).2.1.1.1 p).mdifferentiableAt (by simp))
    exact ⟨⟨⟨⟨(levelDiffeo E hEsnd θ).contMDiff, (levelDiffeo E hEsnd θ).symm.contMDiff, hor⟩,
      fun b hb => (hnear b hb).self_of_nhds⟩, image_empty _⟩, hnear⟩
  refine ⟨fun θ => ⟨_, hmem θ⟩, contMDiff_fst.comp E.contMDiff, fun b hb θ => ?_, fun θ hθ => ?_⟩
  · filter_upwards [hEnear b hb θ] with w hw
    exact congrArg Prod.fst hw
  · have hDid : ∀ w : S × Circle, w.2 = θ → D.symm w = w := fun w hw => by
      have hDw : D w = w := ?_
      · exact (D.symm_apply_eq).2 hDw.symm
      by_cases hwr : w ∈ range (circleCollar c)
      · obtain ⟨q, rfl⟩ := hwr
        rw [hDc, hΓB q (show q.2.2 ∈ Θ₀ from hw.symm ▸ hθ)]
      · exact hDout w fun h => hwr (image_subset_range _ _ h)
    refine Homeomorph.ext fun p => ?_
    show (D.symm (Ψ (p, θ))).1 = _
    rw [hDid _ (by rw [hΨ]), hΨ]

/-- **Straightening of families.**  A smooth family over the circle of diffeomorphisms of a
compact surface fixing the boundary can be replaced by one of diffeomorphisms which are the
identity near the boundary, without change at finitely many given parameters where this holds. -/
theorem exists_nearFixing_circleFamily
    (F : Circle → Surface.diffeoGroup o (∅ : Set S))
    (hF : ContMDiff ((𝓡∂ 2).prod (𝓡 1)) (𝓡∂ 2) ∞ fun w : S × Circle => (F w.2 : S ≃ₜ S) w.1)
    {Θ₀ : Set Circle} (hΘ₀ : Θ₀.Finite) (hFΘ : ∀ θ ∈ Θ₀, (F θ : S ≃ₜ S) ∈ nearFixing o) :
    ∃ K : Circle → nearFixing o,
      ContMDiff ((𝓡∂ 2).prod (𝓡 1)) (𝓡∂ 2) ∞ (fun w : S × Circle => (K w.2 : S ≃ₜ S) w.1) ∧
      (∀ b ∈ (𝓡∂ 2).boundary S, ∀ θ, ∀ᶠ w in 𝓝 ((b, θ) : S × Circle),
        (K w.2 : S ≃ₜ S) w.1 = w.1) ∧
      ∀ θ ∈ Θ₀, (K θ : S ≃ₜ S) = F θ := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := BoundaryChart.isManifold_boundary 2 S
  have : CompactSpace ((𝓡∂ 2).boundary S) := compactSpace_boundary
  obtain ⟨c, hc, hinj, hc0, -, -⟩ := exists_collar_boundary (F := S)
  exact exists_nearFixing_circleFamily_of_collar hc hinj (fun y => (hc0 y).symm ▸ y.2)
    (fun b hb => ⟨⟨b, hb⟩, hc0 _⟩) F hF hΘ₀ hFΘ

/-- **Isotopic diffeomorphisms which are the identity near the boundary are isotopic through such
diffeomorphisms**, the neighbourhood being uniform in time. -/
theorem exists_nearFixing_isotopy {f k : nearFixing o}
    (h : Surface.SmoothIsotopicThrough (𝓡∂ 2) (Surface.diffeoGroup o (∅ : Set S))
      (f : S ≃ₜ S) (k : S ≃ₜ S)) :
    ∃ K : ℝ → nearFixing o,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S => (K w.1 : S ≃ₜ S) w.2) ∧
      (∀ b ∈ (𝓡∂ 2).boundary S, ∀ t, ∀ᶠ w in 𝓝 ((t, b) : ℝ × S),
        (K w.1 : S ≃ₜ S) w.2 = w.2) ∧
      K 0 = f ∧ K 1 = k := by
  obtain ⟨F, hFmem, hFs, h0, h1⟩ := h
  let τ : Circle → ℝ := fun θ => (1 - (θ : ℂ).re) / 2
  have := finrank_real_complex_fact'
  have hcoe : ContMDiff (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    (contMDiff_coe_sphere :
      ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ))
  have hτ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ τ :=
    ((contDiff_const.sub Complex.reCLM.contDiff).div_const 2).contMDiff.comp hcoe
  have hτ0 : τ 1 = 0 := by simp [τ]
  have hτ1 : τ (Circle.exp Real.pi) = 1 := by
    norm_num [τ, Circle.coe_exp, Complex.exp_pi_mul_I]
  obtain ⟨K, hK, hKnear, hKeq⟩ := exists_nearFixing_circleFamily (o := o)
    (fun θ => ⟨F (τ θ), hFmem _⟩) (hFs.comp ((hτ.comp contMDiff_snd).prodMk contMDiff_fst))
    (Θ₀ := {1, Circle.exp Real.pi}) (Set.toFinite _) (by
      rintro θ (rfl | rfl)
      · simp only [hτ0, h0]; exact f.2
      · simp only [hτ1, h1]; exact k.2)
  let γ : ℝ → Circle := fun t => Circle.exp (Real.pi * t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨fun t => K (γ t), hK.comp (contMDiff_snd.prodMk (hγ.comp contMDiff_fst)),
    fun b hb t => ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · have hcont : ContinuousAt (fun w : ℝ × S => (w.2, γ w.1)) (t, b) :=
      (continuous_snd.prodMk (hγ.continuous.comp continuous_fst)).continuousAt
    exact hcont.preimage_mem_nhds (hKnear b hb (γ t))
  · simp only [γ, mul_zero, Circle.exp_zero, hKeq 1 (by simp), hτ0, h0]
  · simp only [γ, mul_one, hKeq (Circle.exp Real.pi) (by simp), hτ1, h1]

end StableMappingClass
