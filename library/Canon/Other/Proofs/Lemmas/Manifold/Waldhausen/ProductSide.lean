import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscLoop
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfGroupIso
import Mathlib.Topology.Homotopy.Product

/-!
# A side carried by two boundary components is a product

A collar of a component of the edge of a connected compact side is itself a compact side, the
product of the component with the interval, in which spheres bound balls. If the group of the
component is that of the side and, moved along a path, that of the rest of the edge, the paths
between edge points of the collar correspond to those of the side, so a peripherally rigid side is
homeomorphic to the product.

## Main results

* `Canon.exists_boundaryPathIso_prod`
* `Canon.Chartwise.IsCompactSide.exists_productCollar`
* `Canon.Chartwise.IsCompactSide.exists_homeomorph_prod_of_bijective`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon

section

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

/-- The two ends of the product with the interval. -/
def productEnds (A : Type*) [TopologicalSpace A] : C(A ⊕ A, A × I) :=
  ⟨Sum.elim (fun s => (s, 0)) fun s => (s, 1), by fun_prop⟩

private theorem path_sum_cases {s t : A ⊕ A} (α : Path s t) :
    (∃ (p q : A) (hp : Sum.inl p = s) (hq : Sum.inl q = t) (β : Path p q),
      α = (β.map continuous_inl).cast hp.symm hq.symm) ∨
    ∃ (p q : A) (hp : Sum.inr p = s) (hq : Sum.inr q = t) (β : Path p q),
      α = (β.map continuous_inr).cast hp.symm hq.symm := by
  have hc : ∀ u, (α u).isLeft = s.isLeft := fun u => by
    have h := PreconnectedSpace.constant (α := I) inferInstance
      (f := fun u => (α u).isLeft)
      ((continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
        Continuous (Sum.isLeft : A ⊕ A → Bool)).comp α.continuous) (x := u) (y := 0)
    rwa [α.source] at h
  let r : C(A ⊕ A, A) := ⟨Sum.elim id id, by fun_prop⟩
  rcases s with p | p
  · refine .inl ⟨p, r t, rfl, ?_, α.map r.continuous, ?_⟩
    · have := hc 1; rw [α.target] at this
      rcases t with q | q <;> simp_all [r]
    · refine Path.ext (funext fun u => ?_)
      show α u = Sum.inl (r (α u))
      have := hc u
      generalize α u = z at this ⊢
      rcases z with q | q
      · rfl
      · simp at this
  · refine .inr ⟨p, r t, rfl, ?_, α.map r.continuous, ?_⟩
    · have := hc 1; rw [α.target] at this
      rcases t with q | q <;> simp_all [r]
    · refine Path.ext (funext fun u => ?_)
      show α u = Sum.inr (r (α u))
      have := hc u
      generalize α u = z at this ⊢
      rcases z with q | q
      · simp at this
      · rfl

/-- Two maps of a path connected space that carry corresponding loops along a class, the first an
isomorphism of groups, have the peripheral paths of the product with the interval. -/
theorem exists_boundaryPathIso_prod [PathConnectedSpace A] (i₀ i₁ : C(A, X)) {a : A}
    (hbij : Bijective (FundamentalGroup.map i₀ a)) (w : Quotient (i₀ a) (i₁ a))
    (hw : ∀ β : Quotient a a, β.map i₀ = w.trans ((β.map i₁).trans w.symm)) :
    Nonempty (BoundaryPathIso (productEnds A)
      (⟨Sum.elim i₀ i₁, i₀.continuous.sumElim i₁.continuous⟩ : C(A ⊕ A, X))
      (ContinuousMap.id (A ⊕ A))) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let pr : C(A × I, A) := ⟨Prod.fst, continuous_fst⟩
  have hpr : Bijective (FundamentalGroup.map pr (a, (0 : I))) := by
    refine ⟨fun γ δ h => ?_, fun γ => ⟨Path.Homotopic.prod γ (Quotient.refl _), ?_⟩⟩
    · rw [← Path.Homotopic.prod_projLeft_projRight γ, ← Path.Homotopic.prod_projLeft_projRight δ]
      exact congrArg₂ Path.Homotopic.prod h (Subsingleton.elim _ _)
    · exact Path.Homotopic.projLeft_prod _ _
  let φ : FundamentalGroup (A × I) (a, (0 : I)) ≃* FundamentalGroup X (i₀ a) :=
    (MulEquiv.ofBijective _ hpr).trans (MulEquiv.ofBijective _ hbij)
  have hφ : ∀ γ : Quotient (a, (0 : I)) (a, 0), φ γ = (γ.map pr).map i₀ := fun γ => rfl
  let δ : ∀ p, Quotient a p := fun p => .mk (PathConnectedSpace.somePath a p)
  let u : ∀ s, Quotient (a, (0 : I)) (productEnds A s) := fun s => match s with
    | Sum.inl p => Path.Homotopic.prod (δ p) (Quotient.refl _)
    | Sum.inr p => Path.Homotopic.prod (δ p) (.mk (PathConnectedSpace.somePath 0 1))
  let v : ∀ s, Quotient (i₀ a) (Sum.elim i₀ i₁ s) := fun s => match s with
    | Sum.inl p => (δ p).map i₀
    | Sum.inr p => w.trans ((δ p).map i₁)
  refine (exists_boundaryPathIso_of_paths (i' := (⟨Sum.elim i₀ i₁,
    i₀.continuous.sumElim i₁.continuous⟩ : C(A ⊕ A, X))) (b := ContinuousMap.id _) φ u v
      fun s t α => ?_).nonempty
  induction α using Path.Homotopic.Quotient.ind with | mk l => ?_
  rcases path_sum_cases l with ⟨p, q, rfl, rfl, β, rfl⟩ | ⟨p, q, rfl, rfl, β, rfl⟩
  · rw [hφ]
    simp only [quotient_map_trans, quotient_map_symm, Path.cast_rfl_rfl]
    rw [show (u (Sum.inl p)).map pr = δ p from Path.Homotopic.projLeft_prod _ _,
      show (u (Sum.inl q)).map pr = δ q from Path.Homotopic.projLeft_prod _ _]
    rfl
  · rw [hφ]
    simp only [quotient_map_trans, quotient_map_symm, Path.cast_rfl_rfl]
    rw [show (u (Sum.inr p)).map pr = δ p from Path.Homotopic.projLeft_prod _ _,
      show (u (Sum.inr q)).map pr = δ q from Path.Homotopic.projLeft_prod _ _]
    have h := hw ((δ p).trans ((Path.Homotopic.Quotient.mk β).trans (δ q).symm))
    simp only [quotient_map_trans, quotient_map_symm] at h
    refine h.trans ?_
    have hs : ((δ q).map i₁).symm.trans w.symm = (w.trans ((δ q).map i₁)).symm := by
      generalize (δ q).map i₁ = d
      induction d using Path.Homotopic.Quotient.ind with | mk d => ?_
      induction w using Path.Homotopic.Quotient.ind with | mk w => ?_
      simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
        Path.trans_symm]
    show _ = (w.trans ((δ p).map i₁)).trans
      (((Path.Homotopic.Quotient.mk β).map i₁).trans (w.trans ((δ q).map i₁)).symm)
    rw [← hs]
    simp only [Path.Homotopic.Quotient.trans_assoc]

end

namespace Chartwise

variable {P : Type} [TopologicalSpace P] [T2Space P] [SigmaCompactSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]

/-- A collar of a proper component of the edge of a connected side in which spheres bound balls is
a compact side, the product of the component with the interval, in which spheres bound balls. -/
theorem IsCompactSide.exists_productCollar {h : P → ℝ} (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x}) (hc : IsPreconnected {x | 0 ≤ h x})
    (hne : {x | 0 ≤ h x} ≠ univ) {A : Type} [TopologicalSpace A] [CompactSpace A]
    [ConnectedSpace A] {i₀ i₁ : C(A, {x // h x = 0})} (hi₀ : Injective i₀)
    (hcompl : IsCompl (range i₀) (range i₁)) :
    ∃ k : P → ℝ, IsCompactSide k ∧ SpheresBoundBalls {x | 0 < k x} ∧ {x | 0 ≤ k x} ≠ univ ∧
      ∃ Φ : A × I ≃ₜ {x // 0 ≤ k x},
        (∀ q, k (Φ q) = 0 ↔ q.2 = 0 ∨ q.2 = 1) ∧ ∀ s, (Φ (s, 0) : P) = i₀ s := by
  obtain ⟨ε, c, hε, hce, hch, hc0⟩ := hh.exists_slab
  obtain ⟨δ, hδ, hδ'⟩ := hh.exists_pos_sub hce.isOpen_range fun x hx =>
    ⟨(⟨x, hx⟩, ⟨0, by norm_num⟩), hc0 ⟨x, hx⟩⟩
  set η := min δ (ε / 2) with hη
  have hη0 : 0 < η := lt_min hδ (half_pos hε)
  obtain ⟨hside, hin⟩ := hδ' η hη0.le (min_le_left _ _)
  set τ := η / ε with hτdef
  have hτ0 : 0 < τ := div_pos hη0 hε
  have hτ1 : τ < 1 := (div_lt_one hε).2 ((min_le_right _ _).trans_lt (half_lt_self hε))
  have hετ : ε * τ = η := by rw [hτdef]; field_simp
  let E := {x | h x = 0}
  let d : E → Ioo (-1 : ℝ) 1 → P := fun s t => c (s, t)
  have hlevel : ∀ y, 0 ≤ h y → h y ≤ η → ∃ (s : E) (t : Ioo (-1 : ℝ) 1),
      d s t = y ∧ (0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ τ) ∧ h y = ε * t := fun y h0 h1 => by
    obtain ⟨⟨s, t⟩, rfl⟩ := hin ⟨h0, h1⟩
    have ht := hch s t
    refine ⟨s, t, rfl, ⟨?_, ?_⟩, ht⟩
    · nlinarith
    · nlinarith
  -- the part below the height
  let k₀ : P → ℝ := fun x => h x * (η - h x)
  have hk₀iff : ∀ x, 0 ≤ k₀ x ↔ 0 ≤ h x ∧ h x ≤ η := fun x => by
    refine ⟨fun hx => ⟨?_, ?_⟩, fun hx => mul_nonneg hx.1 (sub_nonneg.2 hx.2)⟩
    · by_contra hlt
      exact absurd hx (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hlt) (by linarith)))
    · by_contra hlt
      exact absurd hx (not_le.2 (mul_neg_of_pos_of_neg (by linarith) (by linarith)))
  have hk₀ : IsCompactSide k₀ := by
    refine ⟨hh.contMDiff.mul (contMDiff_const.sub hh.contMDiff), fun x hx hd => ?_, ?_⟩
    · have hmd := ((hh.contMDiff x).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
      have h2 : HasFDerivAt (fun r : ℝ => r * (η - r))
          ((η - 2 * h x) • ContinuousLinearMap.id ℝ ℝ) (h x) := by
        refine (((hasDerivAt_id (h x)).mul
          ((hasDerivAt_id (h x)).const_sub η)).hasFDerivAt.congr_fderiv ?_)
        ext
        simp
        ring
      have hne' : (η - 2 * h x) ≠ 0 := by
        rcases mul_eq_zero.1 hx with h0 | h0 <;> intro he <;> linarith
      have h3 := (h2.hasMFDerivAt.comp x hmd).mfderiv.symm.trans hd
      have hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 := by
        rcases mul_eq_zero.1 hx with h0 | h0
        · exact hh.regular x h0
        · intro hd0
          refine hside.regular x (show h x - η = 0 by linarith) ?_
          exact (((hasFDerivAt_id (h x)).sub_const η).hasMFDerivAt.comp x hmd).mfderiv.trans
            ((ContinuousLinearMap.id_comp _).trans hd0)
      refine hreg ((smul_eq_zero.1 (Eq.trans ?_ h3)).resolve_left hne')
      exact ContinuousLinearMap.ext fun v => rfl
    · exact hh.isCompact.of_isClosed_subset
        (isClosed_le continuous_const (hh.contMDiff.continuous.mul
          (continuous_const.sub hh.contMDiff.continuous))) fun x hx => ((hk₀iff x).1 hx).1
  have hmem : ∀ (s : E) (t : Ioo (-1 : ℝ) 1), 0 ≤ (t : ℝ) → (t : ℝ) ≤ τ →
      0 ≤ k₀ (d s t) := fun s t h0 h1 => (hk₀iff _).2 (by
    rw [show h (d s t) = ε * t from hch s t]
    exact ⟨mul_nonneg hε.le h0, hετ ▸ mul_le_mul_of_nonneg_left h1 hε.le⟩)
  have : LocallyPathConnectedSpace {x | 0 ≤ k₀ x} := by
    obtain ⟨_, -⟩ := hk₀.exists_sideManifold
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k₀ x}
  -- its component at the first component of the edge
  let T : A × I → Ioo (-1 : ℝ) 1 := fun q =>
    ⟨τ * q.2, by nlinarith [q.2.2.1], by nlinarith [q.2.2.2, q.2.2.1]⟩
  let F : A × I → P := fun q => d (i₀ q.1) (T q)
  have hFc : Continuous F := hce.continuous.comp
    ((i₀.continuous.comp continuous_fst).prodMk (by fun_prop : Continuous T))
  obtain ⟨a⟩ : Nonempty A := inferInstance
  have hcl : IsClopen (range i₀) := ⟨(isCompact_range i₀.continuous).isClosed, by
    rw [← hcompl.symm.compl_eq]
    exact (isCompact_range i₁.continuous).isClosed.isOpen_compl⟩
  set y₀ := F (a, 0)
  have hy₀ : 0 ≤ k₀ y₀ := hmem _ _ (by simp [T]) (by simp [T, hτ0.le])
  have hrange : connectedComponentIn {x | 0 ≤ k₀ x} y₀ = range F := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · set K := connectedComponentIn {x | 0 ≤ k₀ x} y₀
      have hKr : K ⊆ range c := fun z hz =>
        hin ((hk₀iff z).1 (connectedComponentIn_subset {x | 0 ≤ k₀ x} y₀ hz :))
      let pr : K → E := fun z => (hce.isEmbedding.toHomeomorph.symm ⟨z, hKr z.2⟩).1
      have hprc : Continuous pr := continuous_fst.comp
        (hce.isEmbedding.toHomeomorph.symm.continuous.comp
          (continuous_subtype_val.subtype_mk fun z => hKr z.2))
      have hprd : ∀ (z : K) s t, d s t = z → pr z = s := fun z s t he => by
        show (hce.isEmbedding.toHomeomorph.symm ⟨z, hKr z.2⟩).1 = s
        rw [show (⟨z, hKr z.2⟩ : range c) = hce.isEmbedding.toHomeomorph (s, t) from
          Subtype.ext he.symm, Homeomorph.symm_apply_apply]
      have : PreconnectedSpace K :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
      have hyr := (isPreconnected_range hprc).subset_isClopen hcl
        ⟨pr ⟨y₀, mem_connectedComponentIn hy₀⟩, mem_range_self _,
          a, (hprd _ _ _ rfl).symm⟩ (mem_range_self ⟨y, hy⟩)
      obtain ⟨s, hs⟩ := hyr
      have hy' := (hk₀iff y).1 (connectedComponentIn_subset {x | 0 ≤ k₀ x} y₀ hy :)
      obtain ⟨s', t, hd, ht, -⟩ := hlevel y hy'.1 hy'.2
      refine ⟨(s, ⟨t / τ, div_nonneg ht.1 hτ0.le, (div_le_one hτ0).2 ht.2⟩), ?_⟩
      show d (i₀ s) (T _) = y
      rw [hs, hprd ⟨y, hy⟩ s' t hd, ← hd]
      congr 1
      exact Subtype.ext (mul_div_cancel₀ _ hτ0.ne')
    · exact (isPreconnected_range hFc).subset_connectedComponentIn ⟨(a, 0), rfl⟩
        (range_subset_iff.2 fun q => hmem _ _ (mul_nonneg hτ0.le q.2.2.1)
          (mul_le_of_le_one_right hτ0.le q.2.2.2))
  obtain ⟨k, hk, hkside, hkpos, hkzero⟩ := hk₀.exists_component hy₀
  rw [hrange] at hkside hkpos hkzero
  have hFh : ∀ q, h (F q) = η * q.2 := fun q => by
    rw [show h (F q) = ε * (T q : ℝ) from hch _ _, show (T q : ℝ) = τ * q.2 from rfl, ← mul_assoc,
      hετ]
  have hFi : Injective F := fun q q' he => by
    have h' := hce.injective he
    refine Prod.ext (hi₀ (congrArg Prod.fst h')) (Subtype.ext ?_)
    exact mul_left_cancel₀ hτ0.ne' (congrArg (fun z => ((Prod.snd z : Ioo (-1 : ℝ) 1) : ℝ)) h')
  refine ⟨k, hk, ?_, fun hu => hne (eq_univ_of_forall fun y => ?_), ?_⟩
  · -- the rest of the side is joined to the edge off the collar
    refine hb.of_escape (hkpos.trans_subset fun y hy => ?_) fun y hy hy' => ?_
    · obtain ⟨⟨q, rfl⟩, hpos⟩ := hy
      rcases q.2.2.1.lt_or_eq with h0 | h0
      · show 0 < h (F q)
        rw [hFh]
        exact mul_pos hη0 h0
      · simp [k₀, hFh q, ← h0] at hpos
    let r : {x // 0 ≤ h x} → P := fun y => if hy : h y ≤ η then
        d (hlevel y y.2 hy).choose ⟨τ, by linarith, hτ1⟩
      else y
    have hrh : ∀ y, η ≤ h (r y) := fun y => by
      by_cases hy : h y ≤ η
      · simp only [r, dif_pos hy, d, hch]
        exact hετ.ge
      · simp only [r, dif_neg hy]
        exact (not_le.1 hy).le
    have hrd : ∀ (y : {x // 0 ≤ h x}) (s : E) (t : Ioo (-1 : ℝ) 1), h y ≤ η → d s t = y →
        r y = d s ⟨τ, by linarith, hτ1⟩ := fun y s t hy he => by
      obtain ⟨t', ht', -⟩ := (hlevel y y.2 hy).choose_spec
      simp only [r, dif_pos hy]
      exact congrArg (fun s' => d s' _) (congrArg Prod.fst (hce.injective (ht'.trans he.symm)))
    have hrid : ∀ y : {x // 0 ≤ h x}, η ≤ h y → r y = y := fun y hy => by
      by_cases hy' : h y ≤ η
      · obtain ⟨s, t, hd, -, ht⟩ := hlevel y y.2 hy'
        rw [hrd y s t hy' hd, ← hd]
        congr 1
        exact Subtype.ext (mul_left_cancel₀ hε.ne' (by linarith [hετ]))
      · simp only [r, dif_neg hy']
    have hrc : Continuous r := by
      have hlo : IsClosed {y : {x // 0 ≤ h x} | h y ≤ η} :=
        isClosed_le (hh.contMDiff.continuous.comp continuous_subtype_val) continuous_const
      have hhi : IsClosed {y : {x // 0 ≤ h x} | η ≤ h y} :=
        isClosed_le continuous_const (hh.contMDiff.continuous.comp continuous_subtype_val)
      refine continuousOn_univ.1 ?_
      rw [show (univ : Set {x // 0 ≤ h x}) =
          {y : {x // 0 ≤ h x} | h y ≤ η} ∪ {y : {x // 0 ≤ h x} | η ≤ h y} from
        (eq_univ_of_forall fun y : {x // 0 ≤ h x} => le_total (h y) η).symm]
      refine ContinuousOn.union_of_isClosed ?_ ((continuous_subtype_val).continuousOn.congr
        fun y hy => hrid y hy) hlo hhi
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      have hin' : ∀ z : {y : {x // 0 ≤ h x} | h y ≤ η}, (z.1 : P) ∈ range c :=
        fun z => hin ⟨z.1.2, z.2⟩
      refine Continuous.congr (f := fun z => c
        ((hce.isEmbedding.toHomeomorph.symm ⟨z.1.1, hin' z⟩).1, ⟨τ, by linarith, hτ1⟩))
        (hce.continuous.comp (Continuous.prodMk ?_ continuous_const)) fun z => ?_
      · exact continuous_fst.comp (hce.isEmbedding.toHomeomorph.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hin'))
      refine (hrd z.1 _ (hce.isEmbedding.toHomeomorph.symm ⟨z.1.1, hin' z⟩).2 z.2 ?_).symm
      exact congrArg Subtype.val (hce.isEmbedding.toHomeomorph.apply_symm_apply ⟨z.1.1, hin' z⟩)
    let J : Set (E × Ioo (-1 : ℝ) 1) := {p | p.1 ∈ range i₁ ∧ 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ τ}
    have hJ : IsPreconnected (c '' J) := by
      have : J = range fun q : A × I => ((i₁ q.1 : E), T q) := by
        ext ⟨s, t⟩
        constructor
        · rintro ⟨⟨z, rfl⟩, h0, h1⟩
          exact ⟨(z, ⟨t / τ, div_nonneg h0 hτ0.le, (div_le_one hτ0).2 h1⟩),
            Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hτ0.ne'))⟩
        · rintro ⟨q, hq⟩
          rw [← hq]
          exact ⟨⟨_, rfl⟩, mul_nonneg hτ0.le q.2.2.1, mul_le_of_le_one_right hτ0.le q.2.2.2⟩
      rw [this]
      exact (isPreconnected_range ((i₁.continuous.comp continuous_fst).prodMk
        (by fun_prop : Continuous T))).image _ hce.continuous.continuousOn
    let z₁ : P := d (i₁ a) ⟨0, by norm_num⟩
    have hz₁ : h z₁ = 0 := by rw [show h z₁ = ε * (0 : ℝ) from hch _ _, mul_zero]
    refine ⟨range r ∪ c '' J, IsPreconnected.union (r ⟨z₁, hz₁.ge⟩) (mem_range_self _) ?_
      (by
        have : PreconnectedSpace {x // 0 ≤ h x} := isPreconnected_iff_preconnectedSpace.1 hc
        exact isPreconnected_range hrc) hJ, ?_, ?_, z₁, .inr ⟨(i₁ a, _), ⟨⟨a, rfl⟩, le_rfl,
          hτ0.le⟩, rfl⟩, hz₁⟩
    · refine ⟨(i₁ a, ⟨τ, by linarith, hτ1⟩), ⟨⟨a, rfl⟩, hτ0.le, le_rfl⟩, ?_⟩
      exact (hrd _ _ _ (hz₁.trans_le hη0.le) rfl).symm
    · rcases le_or_gt η (h y) with hy1 | hy1
      · exact .inl ⟨⟨y, hy.le⟩, hrid _ hy1⟩
      · obtain ⟨s, t, hd, ht, -⟩ := hlevel y hy.le hy1.le
        refine .inr ⟨(s, t), ⟨?_, ht⟩, hd⟩
        rcases (codisjoint_iff_le_sup.1 hcompl.codisjoint (mem_univ s)) with ⟨s₀, rfl⟩ | h'
        · refine absurd (hkpos.ge ⟨⟨(s₀, ⟨t / τ, div_nonneg ht.1 hτ0.le,
            (div_le_one hτ0).2 ht.2⟩), ?_⟩, mul_pos hy (sub_pos.2 hy1)⟩) hy'
          rw [← hd]
          exact congrArg (d (i₀ s₀)) (Subtype.ext (mul_div_cancel₀ _ hτ0.ne'))
        · exact h'
    · refine disjoint_left.2 fun z hz hzO => ?_
      obtain ⟨⟨q, rfl⟩, hpos : 0 < h (F q) * (η - h (F q))⟩ := hkpos.le hzO
      rcases hz with ⟨y', hy'⟩ | ⟨⟨s, t⟩, ⟨⟨s₁, rfl⟩, -⟩, hd⟩
      · have h1 := hrh y'
        rw [hy'] at h1
        have h2 : 0 ≤ h (F q) := le_trans hη0.le h1
        nlinarith
      · exact disjoint_left.1 hcompl.disjoint (mem_range_self q.1)
          ⟨s₁, congrArg Prod.fst (hce.injective hd)⟩
  · obtain ⟨q, hq⟩ := hkside.le (hu.ge (mem_univ y))
    show 0 ≤ h y
    rw [← hq, hFh]
    exact mul_nonneg hη0.le q.2.2.1
  · have : CompactSpace (A × I) := inferInstance
    let Φ : A × I ≃ₜ {x // 0 ≤ k x} := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun q => (⟨F q, hkside.ge (mem_range_self q)⟩ : {x // 0 ≤ k x}))
        ⟨fun q q' he => hFi (congrArg Subtype.val he), fun z => (hkside.le z.2).imp
          fun q hq => Subtype.ext hq⟩) (hFc.subtype_mk _)
    refine ⟨Φ, fun q => ?_, fun s => ?_⟩
    · have hz : k (F q) = 0 ↔ k₀ (F q) = 0 :=
        ⟨fun hq => (hkzero.le hq).2, fun hq => hkzero.ge ⟨mem_range_self q, hq⟩⟩
      refine hz.trans ?_
      show h (F q) * (η - h (F q)) = 0 ↔ _
      rw [hFh, mul_eq_zero, ← mul_one_sub, mul_eq_zero, mul_eq_zero, sub_eq_zero]
      simp only [hη0.ne', false_or]
      exact or_congr ⟨fun hq => Subtype.ext hq, fun hq => by rw [hq]; rfl⟩
        ⟨fun hq => Subtype.ext hq.symm, fun hq => by rw [hq]; rfl⟩
    · show c (i₀ s, T (s, 0)) = _
      rw [show T (s, 0) = ⟨0, by norm_num⟩ from Subtype.ext (by simp [T])]
      exact hc0 _

/-- A connected rigid side whose edge has two components, the first with the group of the side
and, along a class, with the loops of the second, is a product that the components end. -/
theorem IsCompactSide.exists_homeomorph_prod_of_bijective {h : P → ℝ} (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x}) (hc : IsPreconnected {x | 0 ≤ h x})
    (hne : {x | 0 ≤ h x} ≠ univ) (hrig : IsPeripherallyRigid P h) {A : Type} [TopologicalSpace A]
    [CompactSpace A] [PathConnectedSpace A] {i₀ i₁ : C(A, {x // h x = 0})} (hi₀ : Injective i₀)
    (hi₁ : Injective i₁) (hcompl : IsCompl (range i₀) (range i₁)) {a : A}
    (hbij : Bijective (FundamentalGroup.map ((edgeIncl h).comp i₀) a))
    (w : Quotient (edgeIncl h (i₀ a)) (edgeIncl h (i₁ a)))
    (hw : ∀ β : Quotient a a, β.map ((edgeIncl h).comp i₀) =
      w.trans ((β.map ((edgeIncl h).comp i₁)).trans w.symm)) :
    ∃ Ψ : A × I ≃ₜ {x // 0 ≤ h x},
      ∀ s, Ψ (s, 0) = edgeIncl h (i₀ s) ∧ Ψ (s, 1) = edgeIncl h (i₁ s) := by
  obtain ⟨k, hk, hkb, hkne, Φ, hΦ, -⟩ := hh.exists_productCollar hb hc hne hi₀ hcompl
  have : T2Space A := .of_injective_continuous hi₀ i₀.continuous
  let fk : A ⊕ A → {x // k x = 0} := fun s =>
    ⟨(Φ (productEnds A s) : P), (hΦ _).2 (by rcases s with s | s <;> simp [productEnds])⟩
  have hfkc : Continuous fk := (continuous_subtype_val.comp
    (Φ.continuous.comp (productEnds A).continuous)).subtype_mk _
  have hfkb : Bijective fk := by
    refine ⟨fun s t he => ?_, fun z => ?_⟩
    · have h' := Φ.injective (Subtype.ext (congrArg (fun z : {x // k x = 0} => (z : P)) he))
      rcases s with s | s <;> rcases t with t | t <;>
        simp_all [productEnds, Prod.ext_iff]
    · obtain ⟨⟨s, t⟩, hq⟩ := Φ.surjective (edgeIncl k z)
      have hz : k (Φ (s, t)) = 0 := hq ▸ z.2
      rcases (hΦ _).1 hz with rfl | rfl
      · exact ⟨.inl s, Subtype.ext (congrArg (fun z : {x // 0 ≤ k x} => (z : P)) hq)⟩
      · exact ⟨.inr s, Subtype.ext (congrArg (fun z : {x // 0 ≤ k x} => (z : P)) hq)⟩
  let fh : A ⊕ A → {x // h x = 0} := Sum.elim i₀ i₁
  have hfhb : Bijective fh := by
    refine ⟨(hi₀.sumElim hi₁ fun s t he =>
      disjoint_left.1 hcompl.disjoint (mem_range_self s) ⟨t, he.symm⟩), fun z => ?_⟩
    rcases (codisjoint_iff_le_sup.1 hcompl.codisjoint (mem_univ z)) with ⟨s, hs⟩ | ⟨s, hs⟩
    exacts [⟨.inl s, hs⟩, ⟨.inr s, hs⟩]
  let ek : A ⊕ A ≃ₜ {x // k x = 0} :=
    hfkc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fk hfkb)
  let eh : A ⊕ A ≃ₜ {x // h x = 0} := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective fh hfhb) (i₀.continuous.sumElim i₁.continuous)
  obtain ⟨Θ⟩ := exists_boundaryPathIso_prod ((edgeIncl h).comp i₀) ((edgeIncl h).comp i₁) hbij w hw
  let Θ₁ := Θ.compHomeomorph (i'' := edgeIncl h) (Homeomorph.refl _)
    (eh : C(A ⊕ A, {x // h x = 0})) fun s => by rcases s with s | s <;> rfl
  let Θ₂ := Θ₁.precompHomeomorph (i'' := edgeIncl k) Φ.symm
    (ek.symm : C({x // k x = 0}, A ⊕ A)) fun z => Φ.injective
      ((Φ.apply_symm_apply _).trans (Subtype.ext
        (congrArg (fun z : {x // k x = 0} => (z : P)) (ek.apply_symm_apply z).symm)))
  obtain ⟨H, hH, -⟩ := hrig k hk hkb hkne (ek.symm.trans eh) Θ₂
  have hend : ∀ q : A ⊕ A, H (Φ (productEnds A q)) = edgeIncl h (fh q) := fun q => by
    rw [show Φ (productEnds A q) = edgeIncl k (ek q) from Subtype.ext rfl, hH]
    show edgeIncl h (eh (ek.symm (ek q))) = _
    rw [ek.symm_apply_apply]
    rfl
  exact ⟨Φ.trans H, fun s => ⟨hend (.inl s), hend (.inr s)⟩⟩

end Chartwise

end Canon

end
