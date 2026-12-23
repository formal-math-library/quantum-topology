import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Segments
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Region
import Mathlib.Analysis.Convex.Contractible

/-!
# Arcs of segments slid along a collar

An annulus whose spanning arc is homotopic into a set that holds both rims has all paths between
rim points homotopic into that set.  If the set is an end of a collar, paths in the annulus
prolonged along the collar are homotopic into its middle.

* `NormalSurfaces.TorusUniqueness.exists_homotopic_into_of_annulus`
* `NormalSurfaces.TorusUniqueness.exists_homotopic_into_middle`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X]

/-- If the spanning arc of an annulus is homotopic into a set that holds the rims, all paths
between rim points are. -/
theorem exists_homotopic_into_of_annulus (a : C(Circle × I, X)) {E : Set X}
    (hrim : ∀ p : Circle × I, p.2 = 0 ∨ p.2 = 1 → a p ∈ E) {η : Path (a (1, 0)) (a (1, 1))}
    (hη : ∀ t, η t ∈ E)
    (hhom : η.Homotopic
      { toFun := fun t => a (1, t)
        continuous_toFun := a.continuous.comp (continuous_const.prodMk continuous_id)
        source' := rfl
        target' := rfl })
    {p p' : Circle × I} (hp : p.2 = 0 ∨ p.2 = 1) (hp' : p'.2 = 0 ∨ p'.2 = 1) (γ : Path p p') :
    ∃ ω : Path (a p) (a p'), (∀ t, ω t ∈ E) ∧ (γ.map a.continuous).Homotopic ω := by
  have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let G {p p' : Circle × I} (γ : Path p p') : Prop :=
    ∃ ω : Path (a p) (a p'), (∀ t, ω t ∈ E) ∧ (γ.map a.continuous).Homotopic ω
  have hhomo : ∀ {p p' : Circle × I} {γ γ' : Path p p'}, γ.Homotopic γ' → G γ' → G γ :=
    fun h ⟨ω, hω, hγ⟩ => ⟨ω, hω, (h.map a).trans hγ⟩
  have htrans : ∀ {p p' p'' : Circle × I} {γ : Path p p'} {γ' : Path p' p''},
      G γ → G γ' → G (γ.trans γ') := fun ⟨ω, hω, hγ⟩ ⟨ω', hω', hγ'⟩ =>
    ⟨ω.trans ω', fun t => (Path.trans_range ω ω').le.trans
      (union_subset (range_subset_iff.2 hω) (range_subset_iff.2 hω')) (mem_range_self t),
      by rw [Path.map_trans]; exact hγ.hcomp hγ'⟩
  have hrims : ∀ {w w' : Circle} {i : I} (δ : Path w w'), i = 0 ∨ i = 1 →
      G (δ.prod (Path.refl i)) :=
    fun δ hi => ⟨_, fun t => hrim _ hi, Path.Homotopic.refl _⟩
  have hmid : ∀ {i j : I} (L : Path i j), i = 0 ∨ i = 1 → j = 0 ∨ j = 1 →
      G ((Path.refl (1 : Circle)).prod L) := by
    let τ : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
    have hflat : ∀ {i : I}, i = 0 ∨ i = 1 → ∀ L : Path i i, G ((Path.refl (1 : Circle)).prod L) :=
      fun hi L => hhomo ⟨Path.Homotopic.prodHomotopy (.refl _)
        (SimplyConnectedSpace.paths_homotopic L (Path.refl _)).some⟩ (hrims _ hi)
    have hτ : G ((Path.refl (1 : Circle)).prod τ) := ⟨η, hη,
      (show ((Path.refl (1 : Circle)).prod τ).map a.continuous = _ from rfl) ▸ hhom.symm⟩
    rintro i j L (rfl | rfl) (rfl | rfl)
    · exact hflat (.inl rfl) L
    · exact hhomo ⟨Path.Homotopic.prodHomotopy (.refl _)
        (SimplyConnectedSpace.paths_homotopic L τ).some⟩ hτ
    · refine hhomo ⟨Path.Homotopic.prodHomotopy (.refl _)
        (SimplyConnectedSpace.paths_homotopic L τ.symm).some⟩ ?_
      obtain ⟨ω, hω, hγ⟩ := hτ
      exact ⟨ω.symm, fun t => hω _, hγ.symm₂⟩
    · exact hflat (.inr rfl) L
  obtain ⟨w, i⟩ := p
  obtain ⟨w', j⟩ := p'
  let γ₁ : Path w w' := γ.map continuous_fst
  let γ₂ : Path i j := γ.map continuous_snd
  let δ : Path w 1 := PathConnectedSpace.somePath w 1
  let δ' : Path 1 w' := δ.symm.trans γ₁
  have h₁ : γ₁.Homotopic (δ.trans ((Path.refl 1).trans δ')) := Path.Homotopic.Quotient.eq.1 (by
    simp only [δ', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm])
  have h₂ : γ₂.Homotopic ((Path.refl i).trans (γ₂.trans (Path.refl j))) :=
    Path.Homotopic.Quotient.eq.1 (by
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl])
  show G γ
  rw [show γ = γ₁.prod γ₂ from Path.ext rfl]
  refine hhomo ⟨Path.Homotopic.prodHomotopy h₁.some h₂.some⟩ ?_
  rw [← Path.trans_prod_eq_prod_trans, ← Path.trans_prod_eq_prod_trans]
  exact htrans (hrims δ hp) (htrans (hmid γ₂ hp hp') (hrims δ' hp'))

variable [T2Space X] {S : Set X} {c : ↥S × ℝ → X}

/-- The part of the lines of a collar between the middle and the points of a closed set in an end
is closed. -/
theorem isClosed_strip (hS : IsCompact S) (hc : IsOpenEmbedding c) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {K : Set X} (hK : IsClosed K) :
    IsClosed (c '' {p | c (p.1, s) ∈ K ∧ 0 ≤ s * p.2 ∧ s * p.2 ≤ 1}) := by
  have hband := isClosed_band hS hc
  refine TorusFamily.isClosed_image_of_subset_band hc hband ((hK.preimage
    (hc.continuous.comp (by fun_prop : Continuous fun p : ↥S × ℝ => (p.1, s)))).inter
    ((isClosed_le continuous_const (continuous_const.mul continuous_snd)).inter
      (isClosed_le (continuous_const.mul continuous_snd) continuous_const))) fun p hp => ?_
  rcases hs with rfl | rfl <;> constructor <;> linarith [hp.2.1, hp.2.2]

/-- The line of the collar from the middle to an end. -/
private def collarLine (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x) (s : ℝ) (x : ↥S) :
    Path (x : X) (c (x, s)) where
  toFun u := c (x, (u : ℝ) * s)
  continuous_toFun := hc.continuous.comp (by fun_prop)
  source' := by simp [h0]
  target' := by simp

/-- A path in a closed set prolonged along a collar to its middle slides along the lines to a path
in the closed set. -/
private theorem exists_slid_path (hS : IsCompact S) (hc : IsOpenEmbedding c)
    (h0 : ∀ x, c (x, 0) = x) {K : Set X} (hKc : IsClosed K) (hcut : K ⊆ cutSet c) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {q q' : ↥S} (hq : c (q, s) ∈ K) (hq' : c (q', s) ∈ K)
    (θ : Path (q : X) q')
    (hθ : ∀ t, θ t ∈ K ∪ c '' {p | c (p.1, s) ∈ K ∧ 0 ≤ s * p.2 ∧ s * p.2 ≤ 1}) :
    ∃ r : Path (c (q, s)) (c (q', s)), (∀ u, r u ∈ K) ∧
      qmk θ = ((qmk (collarLine hc h0 s q)).trans (qmk r)).trans
        (qmk (collarLine hc h0 s q')).symm := by
  have : Nonempty (↥S × ℝ) := ⟨(q, 0)⟩
  let k := hc.toOpenPartialHomeomorph c
  have hk : ∀ p, k.symm (c p) = p := fun p => k.left_inv (mem_univ p)
  have hkc : ContinuousOn k.symm (range c) :=
    hc.toOpenPartialHomeomorph_target c ▸ k.continuousOn_symm
  set W := c '' {p | c (p.1, s) ∈ K ∧ 0 ≤ s * p.2 ∧ s * p.2 ≤ 1}
  have hWc : IsClosed W := isClosed_strip hS hc hs hKc
  have hKW : ∀ p : ↥S × ℝ, c p ∈ K → c p ∈ W → p.2 = s := fun p hpK hpW => by
    obtain ⟨-, h1, h2⟩ := (hc.injective.mem_set_image).1 hpW
    have := (mem_cutSet_iff_one_le_abs hc p).1 (hcut hpK)
    rcases hs with rfl | rfl <;> rcases le_abs.1 this with h | h <;> linarith
  -- the slide
  classical
  let Φ : I × I → X := fun z => if θ z.2 ∈ W then
    c ((k.symm (θ z.2)).1, (1 - (z.1 : ℝ)) * (k.symm (θ z.2)).2 + z.1 * s) else θ z.2
  have hΦW : ∀ z : I × I, θ z.2 ∈ W →
      Φ z = c ((k.symm (θ z.2)).1, (1 - (z.1 : ℝ)) * (k.symm (θ z.2)).2 + z.1 * s) :=
    fun z hz => if_pos hz
  have hΦK : ∀ z : I × I, θ z.2 ∈ K → Φ z = θ z.2 := fun z hz => by
    by_cases hW : θ z.2 ∈ W
    · obtain ⟨p, -, hp⟩ := id hW
      rw [hΦW z hW, ← hp, hk, hKW p (hp ▸ hz) (hp ▸ hW)]
      refine congrArg c (Prod.ext rfl ?_)
      show (1 - (z.1 : ℝ)) * s + z.1 * s = p.2
      rw [hKW p (hp ▸ hz) (hp ▸ hW)]
      ring
    · exact if_neg hW
  have hA : IsClosed {z : I × I | θ z.2 ∈ W} := hWc.preimage (by fun_prop)
  have hB : IsClosed {z : I × I | θ z.2 ∈ K} := hKc.preimage (by fun_prop)
  have hΦ : Continuous Φ := by
    rw [← continuousOn_univ, show (univ : Set (I × I)) = {z | θ z.2 ∈ W} ∪ {z | θ z.2 ∈ K} from
      (eq_univ_of_forall fun z : I × I => (hθ z.2).symm).symm]
    refine ContinuousOn.union_of_isClosed ?_
      ((Continuous.continuousOn (by fun_prop)).congr fun z hz => hΦK z hz) hA hB
    have hsym : ContinuousOn (fun z : I × I => k.symm (θ z.2)) {z | θ z.2 ∈ W} :=
      hkc.comp (Continuous.continuousOn (by fun_prop)) fun z hz => image_subset_range _ _ hz
    have hF : Continuous fun w : I × (↥S × ℝ) =>
        c (w.2.1, (1 - (w.1 : ℝ)) * w.2.2 + w.1 * s) := hc.continuous.comp (by fun_prop)
    refine (hF.comp_continuousOn (continuous_fst.continuousOn.prodMk hsym)).congr fun z hz => ?_
    exact hΦW z hz
  -- the two lines and the slid path
  let line := collarLine hc h0 s
  have hline : ∀ (x : ↥S) (v u : I), θ u = (x : X) → c (x, s) ∈ K →
      Φ (v, u) = line x v := fun x v u hu hx => by
    have hmem : θ u ∈ W := hu ▸ ⟨(x, 0), ⟨hx, by simp, by simp⟩, h0 x⟩
    rw [hΦW _ hmem]
    show c ((k.symm (θ u)).1, (1 - (v : ℝ)) * (k.symm (θ u)).2 + v * s) = c (x, v * s)
    rw [show k.symm (θ u) = (x, 0) from (congrArg k.symm (hu.trans (h0 x).symm)).trans (hk _),
      mul_zero, zero_add]
  let r : Path (c (q, s)) (c (q', s)) :=
    { toFun := fun u => Φ (1, u)
      continuous_toFun := hΦ.comp (by fun_prop)
      source' := by rw [hline q 1 0 θ.source hq]; exact (line q).target
      target' := by rw [hline q' 1 1 θ.target hq']; exact (line q').target }
  have hr : ∀ u, r u ∈ K := fun u => by
    show Φ (1, u) ∈ K
    rcases hθ u with h | h
    · rwa [hΦK _ h]
    · obtain ⟨p, hp, hpe⟩ := id h
      rw [hΦW _ h, ← hpe, hk]
      simpa using hp.1
  exact ⟨r, hr,
    TorusPosition.square_homotopic ⟨Φ, hΦ⟩ θ (line q) r (line q')
      (fun u => by
        show θ u = Φ (0, u)
        rcases hθ u with h | h
        · rw [hΦK _ h]
        · obtain ⟨p, -, hpe⟩ := id h
          rw [hΦW _ h, ← hpe, hk]
          simp)
      (fun v => (hline q v 0 θ.source hq).symm) (fun u => rfl)
      (fun v => (hline q' v 1 θ.target hq').symm)⟩

omit [T2Space X] in
/-- A path in an end of a collar moves along the lines into the middle. -/
private theorem exists_middle_path (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x) {s : ℝ}
    {q q' : ↥S} (ω : Path (c (q, s)) (c (q', s))) (hω : ∀ t, ω t ∈ c '' {p | p.2 = s}) :
    ∃ ω₀ : Path (q : X) q', (∀ t, ω₀ t ∈ S) ∧ qmk ω₀ =
      ((qmk (collarLine hc h0 s q)).trans (qmk ω)).trans (qmk (collarLine hc h0 s q')).symm := by
  have : Nonempty (↥S × ℝ) := ⟨(q, 0)⟩
  let k := hc.toOpenPartialHomeomorph c
  have hk : ∀ p, k.symm (c p) = p := fun p => k.left_inv (mem_univ p)
  have hkc : ContinuousOn k.symm (range c) :=
    hc.toOpenPartialHomeomorph_target c ▸ k.continuousOn_symm
  have hkω : ∀ u, c ((k.symm (ω u)).1, s) = ω u := fun u => by
    obtain ⟨p, hp, hpe⟩ := hω u
    rw [← hpe, hk]
    exact congrArg c (Prod.ext rfl hp.symm)
  have hπ : Continuous fun u => (k.symm (ω u)).1 := continuous_fst.comp
    (hkc.comp_continuous ω.continuous fun u => image_subset_range _ _ (hω u))
  have hend : ∀ {u : I} {x : ↥S}, ω u = c (x, s) → (k.symm (ω u)).1 = x := fun h => by rw [h, hk]
  let ω₀ : Path (q : X) q' :=
    { toFun := fun u => ((k.symm (ω u)).1 : X)
      continuous_toFun := continuous_subtype_val.comp hπ
      source' := congrArg Subtype.val (hend ω.source)
      target' := congrArg Subtype.val (hend ω.target) }
  refine ⟨ω₀, fun u => ((k.symm (ω u)).1).2, TorusPosition.square_homotopic
    ⟨fun z : I × I => c ((k.symm (ω z.2)).1, (z.1 : ℝ) * s), hc.continuous.comp
      ((hπ.comp continuous_snd).prodMk (by fun_prop))⟩ ω₀ (collarLine hc h0 s q) ω
    (collarLine hc h0 s q') (fun u => ?_) (fun v => ?_) (fun u => ?_) (fun v => ?_)⟩
  · show ((k.symm (ω u)).1 : X) = c (_, ((0 : I) : ℝ) * s)
    rw [Set.Icc.coe_zero, zero_mul, h0]
  · show c (q, _) = c (_, _)
    rw [hend ω.source]
  · show ω u = c (_, ((1 : I) : ℝ) * s)
    rw [Set.Icc.coe_one, one_mul, hkω u]
  · show c (q', _) = c (_, _)
    rw [hend ω.target]

/-- Paths in an annulus prolonged along a collar to its middle are homotopic into the middle, if
the spanning arc is homotopic into one end of the collar that holds both rims. -/
theorem exists_homotopic_into_middle (hS : IsCompact S) (hc : IsOpenEmbedding c)
    (h0 : ∀ x, c (x, 0) = x) {a : C(Circle × I, X)} (hai : Injective a)
    (hcut : range a ⊆ cutSet c) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hrim : ∀ p : Circle × I, p.2 = 0 ∨ p.2 = 1 → a p ∈ c '' {p | p.2 = s})
    (hends : ∀ p, a p ∈ c '' {p | p.2 = s} → p.2 = 0 ∨ p.2 = 1)
    {η : Path (a (1, 0)) (a (1, 1))} (hη : ∀ t, η t ∈ c '' {p | p.2 = s})
    (hhom : η.Homotopic
      { toFun := fun t => a (1, t)
        continuous_toFun := a.continuous.comp (continuous_const.prodMk continuous_id)
        source' := rfl
        target' := rfl })
    {q q' : ↥S} (hq : c (q, s) ∈ range a) (hq' : c (q', s) ∈ range a)
    (θ : Path (q : X) q')
    (hθ : ∀ t, θ t ∈ range a ∪
      c '' {p | c (p.1, s) ∈ range a ∧ 0 ≤ s * p.2 ∧ s * p.2 ≤ 1}) :
    ∃ ω : Path (q : X) q', (∀ t, ω t ∈ S) ∧ θ.Homotopic ω := by
  obtain ⟨r, hr, h1⟩ := exists_slid_path hS hc h0 (isCompact_range a.continuous).isClosed hcut hs
    hq hq' θ hθ
  -- the slid path pushed into the end
  let e := (a.continuous.isClosedEmbedding hai).isEmbedding.toHomeomorph
  have hea : ∀ y : range a, a (e.symm y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply y)
  let γ : Path (e.symm ⟨r 0, hr 0⟩) (e.symm ⟨r 1, hr 1⟩) :=
    { toFun := fun u => e.symm ⟨r u, hr u⟩
      continuous_toFun := e.symm.continuous.comp (r.continuous.subtype_mk _)
      source' := rfl
      target' := rfl }
  obtain ⟨ω, hω, hγ⟩ := exists_homotopic_into_of_annulus a hrim hη hhom
    (hends _ (by rw [hea]; exact ⟨(q, s), rfl, r.source.symm⟩))
    (hends _ (by rw [hea]; exact ⟨(q', s), rfl, r.target.symm⟩)) γ
  have hq0 : c (q, s) = a (e.symm ⟨r 0, hr 0⟩) := by rw [hea]; exact r.source.symm
  have hq1 : c (q', s) = a (e.symm ⟨r 1, hr 1⟩) := by rw [hea]; exact r.target.symm
  have hrγ : r = (γ.map a.continuous).cast hq0 hq1 :=
    Path.ext (funext fun u => (hea ⟨r u, hr u⟩).symm)
  have h2 : qmk r = qmk (ω.cast hq0 hq1) :=
    (congrArg qmk hrγ).trans (Path.Homotopic.Quotient.eq.2 (hγ.pathCast hq0 hq1))
  -- back to the middle
  obtain ⟨ω₀, hω₀, h3⟩ := exists_middle_path hc h0 (ω.cast hq0 hq1) hω
  exact ⟨ω₀, hω₀, Path.Homotopic.Quotient.eq.1 (by rw [h1, h2, h3])⟩

end NormalSurfaces.TorusUniqueness
