/-
A homeomorphic product region with a given smooth germ at its sides made smooth inside.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.SmoothEnds
import Canon.Lemmas.Manifold.InjectiveImage
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.BoundaryGerm
import Canon.Lemmas.TopManifold.Closed
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothUpgrade

/-!
# Product regions made smooth inside

Let `K : [0, 1] × S → M` parametrise a region of a three-manifold `M` over a compact surface `S`,
injectively except that the segments over the boundary of `S` are pinched to points.  Let `E` be a
smooth map near the sides of `[0, 1] × S` that agrees with `K` on the sides and sends the points
near them into the region.  Then `E` extends to a parametrisation of the region that is a local
diffeomorphism inside.

Route: the germ of `E` at the boundary of the region extends to a homeomorphism of the region, and
homeomorphisms of three-manifolds are smoothed relative to a closed set where they are local
diffeomorphisms.

## Main results

* `Manifold3.exists_homeomorph_isLocalDiffeomorphAt`: smoothing inside.
* `Manifold3.exists_region_eqOn`: the given germ at the sides.
* `Manifold3.exists_fill`: the two together.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- A parametrised region `k` changed so that it follows a given map `G` near its sides. -/
theorem exists_region_eqOn {X Q M : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Q]
    [CompactSpace Q] [TopologicalSpace M] [T2Space M] {n : ℕ} [NeZero n]
    (hX : TopManifold.IsTopologicalManifold n X) {r : X → M} (hr : Topology.IsEmbedding r)
    {k G : Q → M} (hk : Continuous k) (hkr : range k = range r) {Z Ω : Set Q}
    (hZ : ∀ q, q ∈ Z ↔ k q ∈ r '' TopManifold.boundary n X) (hΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    (hG : ContinuousOn G Ω) (hGr : ∀ q ∈ Ω, G q ∈ range r) (hGZ : ∀ q ∈ Z, G q = k q)
    (hGk : ∀ p ∈ Ω, ∀ q ∈ Ω, G p = G q ↔ k p = k q) :
    ∃ k' : Q → M, Continuous k' ∧ range k' = range k ∧ (∀ p q, k' p = k' q ↔ k p = k q) ∧
      ∃ Ω' : Set Q, IsOpen Ω' ∧ Z ⊆ Ω' ∧ EqOn k' G Ω' := by
  classical
  choose κ hκ using fun x => show r x ∈ range k from hkr ▸ mem_range_self x
  choose ρ hρ using fun q => show k q ∈ range r from hkr ▸ mem_range_self q
  have hρc : Continuous ρ := hr.continuous_iff.2 (by rwa [show r ∘ ρ = k from funext hρ])
  have hκρ : ∀ q, k (κ (ρ q)) = k q := fun q => (hκ _).trans (hρ q)
  have hρκ : ∀ x, ρ (κ x) = x := fun x => hr.injective ((hρ _).trans (hκ x))
  have hρs : Surjective ρ := fun x => ⟨κ x, hρκ x⟩
  -- the saturated part of `Ω`
  let U : Set X := {x | r x ∉ k '' Ωᶜ}
  have hU : IsOpen U :=
    ((hΩ.isClosed_compl.isCompact.image hk).isClosed.preimage hr.continuous).isOpen_compl
  have hUΩ : ∀ q, ρ q ∈ U → q ∈ Ω := fun q hq => by_contra fun h => hq ⟨q, h, (hρ q).symm⟩
  have hκΩ : ∀ x ∈ U, κ x ∈ Ω := fun x hx => hUΩ _ ((hρκ x).symm ▸ hx)
  have hbU : TopManifold.boundary n X ⊆ U := fun x hx ⟨q, hq, h⟩ =>
    hq (hZΩ ((hZ q).2 ⟨x, hx, h.symm⟩))
  -- the germ on the region
  let g : X → X := fun x => if hx : x ∈ U then (hGr (κ x) (hκΩ x hx)).choose else x
  have hg : ∀ x ∈ U, r (g x) = G (κ x) := fun x hx => by
    simp only [g, dif_pos hx]
    exact (hGr (κ x) (hκΩ x hx)).choose_spec
  have hgc : ContinuousOn g U := by
    have : T2Space X := hr.t2Space
    have hq : IsQuotientMap ρ := hρc.isClosedMap.isQuotientMap hρc hρs
    rw [hq.continuousOn_isOpen_iff hU, hr.continuousOn_iff]
    exact (hG.mono hUΩ).congr fun q hq => (hg _ hq).trans
      ((hGk _ (hκΩ _ hq) _ (hUΩ q hq)).2 (hκρ q))
  obtain ⟨e, -, he⟩ := TopManifold.exists_homeomorph_eventuallyEq_boundary hX hU hbU hgc
    (fun x hx y hy h => hr.injective (by
      rw [← hκ, ← hκ, ← hGk _ (hκΩ x hx) _ (hκΩ y hy), ← hg x hx, ← hg y hy, h]))
    fun x hx => hr.injective (by
      rw [hg x (hbU hx), hGZ _ ((hZ _).2 ⟨x, hx, (hκ x).symm⟩), hκ])
  refine ⟨fun q => r (e (ρ q)), hr.continuous.comp (e.continuous.comp hρc), ?_, fun p q => ?_,
    ρ ⁻¹' (U ∩ interior {x | e x = g x}), (hU.inter isOpen_interior).preimage hρc, fun q hq => ?_,
    fun q hq => ?_⟩
  · rw [hkr]
    exact (hρs.range_comp _).trans (e.surjective.range_comp r)
  · rw [hr.injective.eq_iff, e.injective.eq_iff, ← hr.injective.eq_iff, hρ, hρ]
  · obtain ⟨x, hx, h⟩ := (hZ q).1 hq
    have hx' : ρ q = x := hr.injective ((hρ q).trans h.symm)
    rw [mem_preimage, hx']
    exact ⟨hbU hx, mem_interior_iff_mem_nhds.2 (he x hx)⟩
  · show r (e (ρ q)) = G q
    rw [show e (ρ q) = g (ρ q) from (interior_subset hq.2 : ρ q ∈ {x | e x = g x}), hg _ hq.1,
      hGk _ (hκΩ _ hq.1) _ (hUΩ q hq.1), hκρ]

variable {M S : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- A map of `[0, 1] × S` into a three-manifold that is injective inside, and a local diffeomorphism
at the inner points near the sides, becomes one at all inner points after a homeomorphism of the
three-manifold that keeps the values near the sides. -/
theorem exists_homeomorph_isLocalDiffeomorphAt {f : ℝ × S → M}
    (hf : ContinuousOn f (Icc 0 1 ×ˢ univ))
    (hinj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set S), ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (𝓡∂ 2).interior S,
      f p = f q → p = q)
    {Ω : Set (ℝ × S)} (hΩ : IsOpen Ω)
    (hZ : (Icc 0 1 ×ˢ univ) \ (Ioo 0 1 ×ˢ (𝓡∂ 2).interior S) ⊆ Ω)
    (hreg : ∀ q ∈ Ω ∩ Ioo 0 1 ×ˢ (𝓡∂ 2).interior S,
      IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ f q) :
    ∃ T : M ≃ₜ M, (∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (𝓡∂ 2).interior S,
        IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ (T ∘ f) q) ∧
      ∃ Ω' : Set (ℝ × S), IsOpen Ω' ∧
        (Icc 0 1 ×ˢ univ) \ (Ioo 0 1 ×ˢ (𝓡∂ 2).interior S) ⊆ Ω' ∧
        ∀ q ∈ Ω' ∩ Icc 0 1 ×ˢ univ, T (f q) = f q := by
  let Q : Set (ℝ × S) := Icc 0 1 ×ˢ univ
  let W : Set (ℝ × S) := Ioo 0 1 ×ˢ (𝓡∂ 2).interior S
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_univ
  have hWo : IsOpen W := isOpen_Ioo.prod ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
  have hWQ : W ⊆ Q := prod_mono Ioo_subset_Icc_self (subset_univ _)
  have hZc : IsClosed (Q \ W) := (hQ.diff hWo).isClosed
  -- the interiors
  obtain ⟨X, _, _, _, _, ιM, hιM, hιMe, hιMr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 3) M
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨Y, _, _, _, _, ιS, hιS, hιSe, hιSr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 2) S
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
  let J : TopologicalSpace.Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
  let j : J × Y → ℝ × S := Prod.map Subtype.val ιS
  have hj : IsOpenEmbedding j := J.isOpen.isOpenEmbedding_subtypeVal.prodMap hιSe
  have hjr : range j = W := by
    rw [range_prodMap, hιSr, Subtype.range_val]
    rfl
  have hjd : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡∂ 2)) ∞ j := fun p =>
    (J.isLocalDiffeomorph_val p.1).prodMap (hιS p.2)
  have hjW : ∀ p, j p ∈ W := fun p => hjr ▸ mem_range_self p
  -- the map of the interiors
  have hfW : ContinuousOn f W := hf.mono hWQ
  have hfi : InjOn f W := fun p hp q hq h => hinj p (hWQ hp) q hq h
  have hWi : ∀ q ∈ W, (𝓘(ℝ).prod (𝓡∂ 2)).IsInteriorPoint q := fun q hq => by
    show q ∈ (𝓘(ℝ).prod (𝓡∂ 2)).interior (ℝ × S)
    rw [ModelWithCorners.interior_prod, ModelWithCorners.interior_eq_univ]
    exact ⟨trivial, hq.2⟩
  have hdom : ∀ O ⊆ W, IsOpen O → IsOpen (f '' O) ∧ ∀ q ∈ O, (𝓡∂ 3).IsInteriorPoint (f q) :=
    fun O hO hOo => Manifold.isOpen_image_and_isInteriorPoint (by simp) hOo
      (fun q hq => hWi q (hO hq)) (hfW.mono hO) (hfi.mono hO)
  have hfj : IsOpenEmbedding (f ∘ j) := .of_continuous_injective_isOpenMap
    (hfW.comp_continuous hj.continuous hjW) (fun p q h => hj.injective (hfi (hjW p) (hjW q) h))
    fun O hO => by
      rw [image_comp]
      exact (hdom _ (image_subset_iff.2 fun p _ => hjW p) (hj.isOpenMap O hO)).1
  choose e he using fun p => show f (j p) ∈ range ιM from hιMr ▸ (hdom W subset_rfl hWo).2 _ (hjW p)
  have hee : IsOpenEmbedding e := .of_comp e hιMe (by rwa [show ιM ∘ e = f ∘ j from funext he])
  -- neighbourhoods of the sides
  obtain ⟨Ω₁, hΩ₁, hZ₁, hΩ₁Ω⟩ := normal_exists_closure_subset hZc hΩ hZ
  obtain ⟨Ω₂, hΩ₂, hZ₂, hΩ₂Ω₁⟩ := normal_exists_closure_subset hZc hΩ₁ hZ₁
  have hcpt : ∀ O : Set (ℝ × S), IsOpen O → Q \ W ⊆ O → IsCompact (j ⁻¹' Oᶜ) := fun O hO hZO => by
    have h : j ⁻¹' Oᶜ = j ⁻¹' (Q \ O) := ext fun p => ⟨fun hp => ⟨hWQ (hjW p), hp⟩, And.right⟩
    exact h ▸ hj.isInducing.isCompact_preimage' (hQ.diff hO)
      fun q hq => hjr ▸ by_contra fun h => hq.2 (hZO ⟨hq.1, h⟩)
  obtain ⟨T₀, hT₀, hreg₀⟩ := SeifertIsotopy.exists_isIsotopicToIdRel_regular_embedding
    (I := 𝓘(ℝ).prod (𝓡 2)) (by simp) hee (C := j ⁻¹' Ω₁ᶜ) (K := j ⁻¹' closure Ω₁)
    (U := j ⁻¹' (closure Ω₂)ᶜ) (D := j ⁻¹' Ω₂ᶜ) (hcpt Ω₁ hΩ₁ hZ₁)
    (isClosed_closure.preimage hj.continuous)
    (fun p hp => (hιM (e p)).of_comp hee.continuous.continuousAt
      (((hjd p).comp (K := 𝓡∂ 3) (P := M) (hreg _ ⟨hΩ₁Ω hp, hjW p⟩)).congr_of_eventuallyEq
        (.of_forall he)))
    (isClosed_closure.isOpen_compl.preimage hj.continuous)
    (preimage_mono (compl_subset_compl.2 hΩ₂Ω₁)) (hcpt Ω₂ hΩ₂ hZ₂)
    (preimage_mono (compl_subset_compl.2 subset_closure))
  obtain ⟨T, hT, hTι, hTout⟩ := hT₀.exists_extend hιMe ((hcpt Ω₂ hΩ₂ hZ₂).image hee.continuous)
    subset_union_left
  refine ⟨T, fun q hq => ?_, Ω₂, hΩ₂, hZ₂, fun q hq => ?_⟩
  · obtain ⟨p, rfl⟩ : q ∈ range j := hjr ▸ hq
    have hp : p ∈ j ⁻¹' Ω₁ᶜ ∪ j ⁻¹' closure Ω₁ :=
      (em (j p ∈ Ω₁)).elim (fun h => .inr (subset_closure h)) .inl
    refine (hjd p).of_comp_right (((hreg₀ p hp).comp (K := 𝓡∂ 3) (P := M)
      (hιM _)).congr_of_eventuallyEq (.of_forall fun x => ?_))
    show T (f (j x)) = ιM (T₀ (e x))
    rw [← hTι, he]
  · refine hTout _ ?_
    rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    exact hp (hinj q hq.2 (j p) (hjW p) (h.symm.trans (he p)) ▸ hq.1)

open scoped unitInterval in
/-- **Filling.**  A parametrised region over a compact surface, pinched over the boundary of the
surface, has a parametrisation that is a local diffeomorphism inside and agrees near the sides with
a given map `E` with this property. -/
theorem exists_fill {h : S × I → M} (hh : IsEmbedding h) {K : I × S → M} (hK : Continuous K)
    (hKr : range K = range h)
    (hKi : ∀ p q, K p = K q ↔ p.2 = q.2 ∧ (p.2 ∈ (𝓡∂ 2).boundary S ∨ p.1 = q.1))
    (hKb : ∀ p q, K p = h q → ((q.1 ∈ (𝓡∂ 2).boundary S ∨ q.2 = 0 ∨ q.2 = 1) ↔
      (p.2 ∈ (𝓡∂ 2).boundary S ∨ p.1 = 0 ∨ p.1 = 1)))
    {E : ℝ × S → M} {O : Set (ℝ × S)} (hO : IsOpen O)
    (hOb : ∀ (t : I) x, (x ∈ (𝓡∂ 2).boundary S ∨ t = 0 ∨ t = 1) → ((t : ℝ), x) ∈ O ∧
      E (t, x) = K (t, x))
    (hE : ContinuousOn E (O ∩ Icc 0 1 ×ˢ univ))
    (hEi : ∀ p ∈ O, ∀ q ∈ O, p.1 ∈ Icc (0 : ℝ) 1 → q.1 ∈ Icc (0 : ℝ) 1 → E p = E q →
      p.2 = q.2 ∧ (p.2 ∈ (𝓡∂ 2).boundary S ∨ p.1 = q.1))
    (hEr : ∀ p ∈ O, p.1 ∈ Icc (0 : ℝ) 1 → E p ∈ range h)
    (hEd : ∀ p ∈ O, p.1 ∈ Ioo (0 : ℝ) 1 → p.2 ∉ (𝓡∂ 2).boundary S →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ E p) :
    ∃ (F : ℝ × S → M) (O' : Set (ℝ × S)), IsOpen O' ∧ O' ⊆ O ∧
      (∀ (t : I) x, (x ∈ (𝓡∂ 2).boundary S ∨ t = 0 ∨ t = 1) → ((t : ℝ), x) ∈ O') ∧
      (∀ p ∈ O', p.1 ∈ Icc (0 : ℝ) 1 → F p = E p) ∧
      (∀ p : ℝ × S, p.1 ∈ Ioo (0 : ℝ) 1 → p.2 ∉ (𝓡∂ 2).boundary S →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ F p) ∧
      ∀ p q : ℝ × S, p.1 ∈ Icc (0 : ℝ) 1 → q.1 ∈ Icc (0 : ℝ) 1 → F p = F q →
        p.2 = q.2 ∧ (p.2 ∈ (𝓡∂ 2).boundary S ∨ p.1 = q.1) := by
  have hS : TopManifold.IsTopologicalManifold 2 S :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩
  have hbd := hS.boundary_prod_unitInterval
  -- the region follows `E` near its sides
  let ι : I × S → ℝ × S := fun p => (p.1, p.2)
  have hι : Continuous ι := by fun_prop
  have hιI : ∀ p, (ι p).1 ∈ Icc (0 : ℝ) 1 := fun p => p.1.2
  have hEK : ∀ p : I × S, ι p ∈ O → ∀ q : I × S, ι q ∈ O → (E (ι p) = E (ι q) ↔ K p = K q) := by
    refine fun p hp q hq => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h2, h1⟩ := hEi _ hp _ hq (hιI p) (hιI q) h
      exact (hKi p q).2 ⟨h2, h1.imp_right Subtype.ext⟩
    · obtain ⟨h2, hb | h1⟩ := (hKi p q).1 h
      · exact (hOb p.1 p.2 (.inl hb)).2.trans (h.trans (hOb q.1 q.2 (.inl (h2 ▸ hb))).2.symm)
      · rw [Prod.ext h1 h2]
  obtain ⟨k', hk', -, hk'i, Ω₀, hΩ₀, hZ₀, hk'G⟩ := exists_region_eqOn
    (hS.prod_one TopManifold.isTopologicalManifold_unitInterval) hh hK hKr
    (Z := {q | q.2 ∈ (𝓡∂ 2).boundary S ∨ q.1 = 0 ∨ q.1 = 1}) (Ω := ι ⁻¹' O) (G := E ∘ ι)
    (fun q => by
      rw [hbd, TopManifold.boundary_eq_modelBoundary]
      refine ⟨fun hq => ?_, fun ⟨x, hx, h⟩ => (hKb q x h.symm).1 hx⟩
      obtain ⟨x, hx⟩ := hKr.subset (mem_range_self q)
      exact ⟨x, (hKb q x hx.symm).2 hq, hx⟩) (hO.preimage hι) (fun q hq => (hOb _ _ hq).1)
    (hE.comp hι.continuousOn fun q hq => ⟨hq, hιI q, trivial⟩)
    (fun q hq => hEr _ hq (hιI q)) (fun q hq => (hOb _ _ hq).2) fun p hp q hq => hEK p hp q hq
  let ret : ℝ × S → I × S := fun q => (projIcc 0 1 zero_le_one q.1, q.2)
  have hret : ∀ q : ℝ × S, q.1 ∈ Icc (0 : ℝ) 1 → ι (ret q) = q := fun q hq =>
    Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hq)) rfl
  have hretc : Continuous ret := by fun_prop
  let f : ℝ × S → M := fun q => k' (ret q)
  have hfE : ∀ q ∈ ret ⁻¹' Ω₀, q.1 ∈ Icc (0 : ℝ) 1 → f q = E q := fun q hq hq1 =>
    (hk'G hq).trans (congrArg E (hret q hq1))
  have hfi : ∀ p q : ℝ × S, p.1 ∈ Icc (0 : ℝ) 1 → q.1 ∈ Icc (0 : ℝ) 1 → f p = f q →
      p.2 = q.2 ∧ (p.2 ∈ (𝓡∂ 2).boundary S ∨ p.1 = q.1) := fun p q hp hq h => by
    obtain ⟨h2, h1⟩ := (hKi _ _).1 ((hk'i _ _).1 h)
    refine ⟨h2, h1.imp_right fun h1 => ?_⟩
    rw [← hret p hp, ← hret q hq]
    exact congrArg Subtype.val h1
  have hint : ∀ x : S, x ∈ (𝓡∂ 2).interior S ↔ x ∉ (𝓡∂ 2).boundary S := fun x => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
  have hside : ∀ q ∈ (Icc 0 1 ×ˢ univ) \ (Ioo 0 1 ×ˢ (𝓡∂ 2).interior S),
      (ret q).2 ∈ (𝓡∂ 2).boundary S ∨ (ret q).1 = 0 ∨ (ret q).1 = 1 := fun q hq => by
    have h1 : ((ret q).1 : ℝ) = q.1 := congrArg Prod.fst (hret q hq.1.1)
    by_contra! h
    refine hq.2 ⟨?_, (hint _).2 h.1⟩
    rw [← h1]
    exact ⟨unitInterval.pos_iff_ne_zero.2 h.2.1, unitInterval.lt_one_iff_ne_one.2 h.2.2⟩
  -- and is smooth inside
  obtain ⟨T, hT, Ω₂, hΩ₂, hZ₂, hTf⟩ := exists_homeomorph_isLocalDiffeomorphAt
    (hk'.comp hretc).continuousOn
    (fun p hp q hq h => by
      obtain ⟨h2, h1⟩ := hfi p q hp.1 (Ioo_subset_Icc_self hq.1) h
      exact Prod.ext (h1.resolve_left (h2 ▸ (hint _).1 hq.2)) h2)
    ((hΩ₀.preimage hretc).inter hO) (fun q hq => ⟨hZ₀ (hside q hq), by
      rw [← hret q hq.1.1]
      exact (hOb _ _ (hside q hq)).1⟩)
    fun q hq => (hEd q hq.1.2 hq.2.1 ((hint _).1 hq.2.2)).congr_of_eventuallyEq (by
      filter_upwards [(hΩ₀.preimage hretc).mem_nhds hq.1.1,
        (isOpen_Ioo.preimage continuous_fst).mem_nhds hq.2.1] with x hx hx1
      exact hfE x hx (Ioo_subset_Icc_self hx1))
  refine ⟨T ∘ f, O ∩ (ret ⁻¹' Ω₀ ∩ Ω₂), hO.inter ((hΩ₀.preimage hretc).inter hΩ₂),
    inter_subset_left, fun t x hx => ?_, fun p hp hp1 => ?_,
    fun p hp hpb => hT p ⟨hp, (hint _).2 hpb⟩, fun p q hp hq h => hfi p q hp hq (T.injective h)⟩
  · have hr : ret (t, x) = (t, x) := Prod.ext (projIcc_val zero_le_one t) rfl
    refine ⟨(hOb t x hx).1, ?_, hZ₂ ⟨⟨t.2, trivial⟩, fun h => ?_⟩⟩
    · rw [mem_preimage, hr]
      exact hZ₀ hx
    · rcases hx with hx | rfl | rfl
      · exact (hint _).1 h.2 hx
      · exact lt_irrefl _ h.1.1
      · exact lt_irrefl _ h.1.2
  · exact (hTf p ⟨hp.2.2, hp1, trivial⟩).trans (hfE p hp.2.1 hp1)

end Manifold3
