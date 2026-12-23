import Canon.Manifold3.ThurstonNorm.Proofs.ProductRecognition.EndClasses
import Canon.Manifold3.ThurstonNorm.Proofs.ProductRecognition.ProductModel
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfNaturalClasses
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TopologicalRigidity
import Canon.Other.Proofs.Lemmas.Topology.LocalCocycle

/-!
# A manifold with the groups of two ends of its boundary is a product

A compact connected orientable irreducible 3-manifold whose boundary consists of two connected
surfaces, each carrying its fundamental group, and a product over their boundaries is the product
of either surface with the interval, by a homeomorphism that is the given one on the first end and
on the side.

Route: the product is an irreducible manifold with the same classes of paths between boundary
points, so peripheral rigidity gives the homeomorphism.

## Main results

* `Canon.exists_homeomorph_prod_of_ends`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Manifold
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans refl_trans trans_refl)

namespace Canon

variable {W : Type} [TopologicalSpace W]

/-- Natural classes stay natural under equal names of their last ends. -/
private theorem natural_cast_right {a c a₁ c₁ b d : W} {γ : Quotient a c} {δ : Quotient a₁ c₁}
    {μ : Quotient a a₁} {ν : Quotient c c₁} (h : γ.trans ν = μ.trans δ) (eb : b = a₁)
    (ed : d = c₁) : γ.trans (ν.cast rfl ed) = (μ.cast rfl eb).trans (δ.cast eb ed) := by
  subst eb ed
  simpa using h

/-- A composite under equal names of its three points. -/
private theorem refl_trans_cast {a b c a' b' c' : W} {μ : Quotient a b} {δ : Quotient b c}
    {ν : Quotient a c} (h : ν = μ.trans δ) (ea : a' = a) (eb : b' = b) (ec : c' = c) :
    (Quotient.refl a').trans (ν.cast ea ec) = (μ.cast ea eb).trans (δ.cast eb ec) := by
  subst ea eb ec
  simp [h]

/-- The class of a constant path under equal names of its point. -/
private theorem refl_cast {a x y : W} (hx : x = a) (hy : y = a) :
    (Quotient.refl a).cast hx hy = (Quotient.refl x).cast rfl (hy.trans hx.symm) := by
  subst hx hy
  simp

section Side

variable {B : Type*} [TopologicalSpace B] (side : C(B × I, W))

/-- The column of a side over a point. -/
private def column (q : B) : C(I, W) := ⟨fun t => side (q, t), by fun_prop⟩

/-- The class of a part of a column. -/
private def columnClass (q : B) (s t : I) : Quotient (side (q, s)) (side (q, t)) :=
  haveI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s t)).map (column side q)

/-- The classes of the segments of a column compose, up to a path between their ends. -/
private theorem columnClass_trans (q : B) {r s t : I} (γ : Quotient s t) :
    columnClass side q r t = (columnClass side q r s).trans (γ.map (column side q)) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact (congrArg (Path.Homotopic.Quotient.map · (column side q)) (Subsingleton.elim _ _)).trans
    (quotient_map_trans (column side q) (.mk (PathConnectedSpace.somePath r s)) γ)

/-- The class of a degenerate segment of a column is trivial. -/
private theorem columnClass_self (q : B) (s : I) :
    columnClass side q s s = .refl (side (q, s)) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  rw [columnClass, show Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s s) = .refl s from
    Subsingleton.elim _ _]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- The class of a wall is that of its whole column. -/
private theorem wallClass_eq_columnClass (q : B) : wallClass side q = columnClass side q 0 1 := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  rw [columnClass, show Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (0 : I) 1) =
    .mk ⟨⟨id, continuous_id⟩, rfl, rfl⟩ from Subsingleton.elim _ _]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

end Side

variable (P : MarkedSurface)

/-- The two ends and the product over the boundary in the product with the interval. -/
private def productRim : Set (P.carrier × I) := {z | z.1 ∈ P.boundary ∨ z.2 = 0 ∨ z.2 = 1}

/-- The boundary of a bordered surface is closed. -/
private theorem isClosed_boundary : IsClosed P.boundary := by
  rw [show P.boundary = manifoldBoundary 2 P.carrier from manifoldBoundary_eq_boundary.symm]
  exact isOpen_manifoldInterior.isClosed_compl

/-- The rim of the product is closed. -/
private theorem isClosed_productRim : IsClosed (productRim P) :=
  ((isClosed_boundary P).preimage continuous_fst).union
    ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_snd continuous_const))

/-- The product with the interval has the classes of paths of the first factor. -/
private theorem bijective_map_fst {A : Type*} [TopologicalSpace A] (x y : A × I) :
    Bijective fun γ : Quotient x y => γ.map (⟨Prod.fst, continuous_fst⟩ : C(A × I, A)) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  refine ⟨fun γ δ h => ?_, fun γ => ⟨Path.Homotopic.prod γ (.mk (PathConnectedSpace.somePath s t)),
    Path.Homotopic.projLeft_prod _ _⟩⟩
  rw [← Path.Homotopic.prod_projLeft_projRight γ, ← Path.Homotopic.prod_projLeft_projRight δ]
  exact congrArg₂ Path.Homotopic.prod h (Subsingleton.elim _ _)

variable {P}

open scoped Classical in
/-- Classes natural along the paths of the rim that stay in an end or over a point of the boundary
are natural along all of them. -/
private theorem rim_induction {F G : C(productRim P, W)}
    (κ : ∀ z, Quotient (F z) (G z))
    (hend : ∀ k : I, k = 0 ∨ k = 1 → ∀ {a b : productRim P} (α : Path a b),
      (∀ u, (α u).1.2 = k) →
      ((Path.Homotopic.Quotient.mk α).map F).trans (κ b) =
        (κ a).trans ((Path.Homotopic.Quotient.mk α).map G))
    (hvert : ∀ p ∈ P.boundary, ∀ {a b : productRim P} (α : Path a b), (∀ u, (α u).1.1 = p) →
      ((Path.Homotopic.Quotient.mk α).map F).trans (κ b) =
        (κ a).trans ((Path.Homotopic.Quotient.mk α).map G))
    {a b : productRim P} (α : Quotient a b) :
    (α.map F).trans (κ b) = (κ a).trans (α.map G) := by
  let U : productRim P → Set (productRim P) := fun z =>
    if z.1.2 < 1 then {w | w.1.2 < 1} else {w | 0 < w.1.2}
  have hsnd : Continuous fun w : productRim P => w.1.2 :=
    continuous_snd.comp continuous_subtype_val
  refine pathClass_induction_of_small (U := U) (fun z => ?_) (fun z => ?_)
    (P := fun {a b} α => (α.map F).trans (κ b) = (κ a).trans (α.map G))
    (fun z {a b} α hα => ?_) (fun {a b c} p q hp hq => ?_) α
  · by_cases h : z.1.2 < 1 <;> simp only [U, h, if_true, if_false]
    · exact isOpen_lt hsnd continuous_const
    · exact isOpen_lt continuous_const hsnd
  · by_cases h : z.1.2 < 1 <;> simp only [U, h, if_true, if_false, mem_ofPred_eq]
    exact lt_of_lt_of_le zero_lt_one (not_lt.1 h)
  · obtain ⟨k, hk, hne⟩ : ∃ k : I, (k = 0 ∨ k = 1) ∧
        ∀ u, (α u).1.2 = k ∨ (α u).1.1 ∈ P.boundary := by
      by_cases h : z.1.2 < 1
      · refine ⟨0, .inl rfl, fun u => ?_⟩
        have hu := hα (mem_range_self u)
        simp only [U, h, if_true, mem_ofPred_eq] at hu
        rcases (α u).2 with hb | hb | hb
        exacts [.inr hb, .inl hb, absurd hb hu.ne]
      · refine ⟨1, .inr rfl, fun u => ?_⟩
        have hu := hα (mem_range_self u)
        simp only [U, h, if_false, mem_ofPred_eq] at hu
        rcases (α u).2 with hb | hb | hb
        exacts [.inr hb, absurd hb hu.ne', .inl hb]
    clear hα
    obtain ⟨m, hs, ht⟩ := α
    change m 0 = a at hs
    change m 1 = b at ht
    subst hs ht
    obtain ⟨ι, hι⟩ : ∃ ι : Path (0 : I) 1, ∀ u, ι u = u :=
      ⟨⟨⟨id, continuous_id⟩, rfl, rfl⟩, fun u => rfl⟩
    change ∀ u, (m u).1.2 = k ∨ (m u).1.1 ∈ P.boundary at hne
    let mid : I → I → I := fun s t => ⟨(1 - (s : ℝ)) * t + s * k,
      add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) t.2.1) (mul_nonneg s.2.1 k.2.1),
      by nlinarith [s.2.1, s.2.2, t.2.2, k.2.2]⟩
    have hmem : ∀ s u, ((m u).1.1, mid s (m u).1.2) ∈ productRim P := fun s u => by
      rcases hne u with h | h
      · refine .inr ?_
        have : mid s (m u).1.2 = k := Subtype.ext (by simp only [mid, h]; ring)
        rcases hk with hk | hk
        exacts [.inl (this.trans hk), .inr (this.trans hk)]
      · exact .inl h
    let m₁ : C(I, productRim P) :=
      ⟨fun u => ⟨((m u).1.1, mid 1 (m u).1.2), hmem 1 u⟩, by fun_prop⟩
    let H : m.Homotopy m₁ :=
      { toFun := fun q => ⟨((m q.2).1.1, mid q.1 (m q.2).1.2), hmem _ _⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun u => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [mid])))
        map_one_left := fun u => rfl }
    have hev : ∀ u, ((Path.Homotopic.Quotient.mk (H.evalAt u)).map F).trans (κ (m₁ u)) =
        (κ (m u)).trans ((Path.Homotopic.Quotient.mk (H.evalAt u)).map G) := fun u => by
      rcases hne u with h | h
      · exact hend k hk (H.evalAt u) fun s => Subtype.ext (by
          show (1 - (s : ℝ)) * ((m u).1.2 : ℝ) + s * k = k
          rw [h]
          ring)
      · exact hvert _ h (H.evalAt u) fun s => rfl
    have h1 := hend k hk (ι.map m₁.continuous) fun u => Subtype.ext (by
        show (1 - ((1 : I) : ℝ)) * ((m (ι u)).1.2 : ℝ) + ((1 : I) : ℝ) * k = k
        simp)
    have hsq := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H ι)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at hsq
    rw [show Path.Homotopic.Quotient.mk (⟨m, rfl, rfl⟩ : Path (m 0) (m 1)) =
        Path.Homotopic.Quotient.mk (ι.map m.continuous) from
      congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => congrArg m (hι u).symm))]
    generalize Path.Homotopic.Quotient.mk (ι.map m.continuous) = μ at hsq ⊢
    have e0 := hev 0
    have e1 := hev 1
    generalize Path.Homotopic.Quotient.mk (H.evalAt 0) = ε₀ at hsq e0
    generalize Path.Homotopic.Quotient.mk (H.evalAt 1) = ε₁ at hsq e1
    generalize Path.Homotopic.Quotient.mk (ι.map m₁.continuous) = μ₁ at hsq h1
    obtain rfl : μ = (ε₀.trans μ₁).trans ε₁.symm := by
      rw [← hsq, trans_assoc, trans_symm, trans_refl]
    simp only [quotient_map_trans, quotient_map_symm, trans_assoc]
    have e1' : (ε₁.map F).symm.trans (κ (m 1)) = (κ (m₁ 1)).trans (ε₁.map G).symm := by
      have h2 := congrArg (fun r => ((ε₁.map F).symm.trans r).trans (ε₁.map G).symm) e1
      simp only [trans_assoc, trans_symm, trans_refl] at h2
      rw [← trans_assoc (ε₁.map F).symm, symm_trans, refl_trans] at h2
      exact h2.symm
    rw [e1', ← trans_assoc (μ₁.map F), h1, trans_assoc, ← trans_assoc (ε₀.map F), e0, trans_assoc]
  · show ((p.trans q).map F).trans (κ c) = (κ a).trans ((p.trans q).map G)
    rw [quotient_map_trans, quotient_map_trans, trans_assoc, hq, ← trans_assoc, hp, trans_assoc]

/-- **A manifold with the groups of two ends is a product.** A compact connected orientable
irreducible 3-manifold whose boundary is made of two surfaces, each carrying its group and the
first with non-trivial group, and a product over their boundaries is the product of the first with
the interval, by a homeomorphism that is the given one on the first end and on the side and
extends the matching of the boundaries on the second. -/
theorem exists_homeomorph_prod_of_ends {W : Type} [TopologicalSpace W] [CompactSpace W]
    [ConnectedSpace W] (hW : IsIrreducible W) (hWo : IsOrientableManifold 3 W)
    {P Q : MarkedSurface} [ConnectedSpace P.carrier] [ConnectedSpace Q.carrier]
    (hP : ∀ x : P.carrier, Nontrivial (FundamentalGroup P.carrier x))
    (i₀ : C(P.carrier, W)) (i₁ : C(Q.carrier, W)) (β : P.boundary ≃ₜ Q.boundary)
    (side : C(P.boundary × I, W)) (hi₀ : IsEmbedding i₀) (hi₁ : IsEmbedding i₁)
    (hside : IsEmbedding side) (h0 : ∀ p, side (p, 0) = i₀ p.1)
    (h1 : ∀ p, side (p, 1) = i₁ (β p).1) (hdisj : Disjoint (range i₀) (range i₁))
    (hside0 : range side ∩ range i₀ ⊆ i₀ '' P.boundary)
    (hside1 : range side ∩ range i₁ ⊆ i₁ '' Q.boundary)
    (hbd : manifoldBoundary 3 W = range i₀ ∪ range side ∪ range i₁)
    (hπ₀ : ∀ x, Bijective (FundamentalGroup.map i₀ x))
    (hπ₁ : ∀ x, Bijective (FundamentalGroup.map i₁ x)) :
    ∃ (g : P.carrier ≃ₜ Q.carrier) (H : P.carrier × I ≃ₜ W),
      (∀ x, H (x, 0) = i₀ x) ∧ (∀ x, H (x, 1) = i₁ (g x)) ∧
      (∀ p : P.boundary, g p.1 = (β p).1) ∧ ∀ p t, H ((p : P.boundary).1, t) = side (p, t) := by
  classical
  by_contra hG
  obtain ⟨g, hg, κ', hκ', hκw⟩ :=
    exists_end_homeomorph hWo hP i₀ i₁ β side hi₀ hi₁ h0 h1 hdisj hbd hπ₀ hπ₁
  obtain ⟨hMi, hMo, hMb⟩ := prod_interval_model hW hWo hP i₀ side hi₀ hside h0 hside0
    (hbd ▸ fun x hx => .inl (.inl hx)) (hbd ▸ fun x hx => .inl (.inr hx)) fun x => (hπ₀ x).1
  have := hWo.1.t2Space
  let A := productRim P
  let g₀ : A → W := fun z => if z.1.2 = 0 then i₀ z.1.1 else if z.1.2 = 1 then i₁ (g z.1.1)
    else if h : z.1.1 ∈ P.boundary then side (⟨_, h⟩, z.1.2) else i₀ z.1.1
  have hG0 : ∀ z : A, z.1.2 = 0 → g₀ z = i₀ z.1.1 := fun z h => if_pos h
  have hG1 : ∀ z : A, z.1.2 = 1 → g₀ z = i₁ (g z.1.1) := fun z h => by
    simp only [g₀, h, one_ne_zero, if_false, if_true]
  have hGs : ∀ (z : A) (h : z.1.1 ∈ P.boundary), g₀ z = side (⟨_, h⟩, z.1.2) := fun z h => by
    by_cases h' : z.1.2 = 0
    · rw [hG0 z h', h', h0]
    by_cases h'' : z.1.2 = 1
    · rw [hG1 z h'', h'', h1, hg ⟨_, h⟩]
    simp only [g₀, h', h'', if_false, dif_pos h]
  have hGc : Continuous g₀ := by
    have c1 : Continuous fun z : A => z.1.1 := continuous_fst.comp continuous_subtype_val
    have c2 : Continuous fun z : A => z.1.2 := continuous_snd.comp continuous_subtype_val
    have hS : ContinuousOn g₀ {z : A | z.1.1 ∈ P.boundary} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (side.continuous.comp (((c1.comp continuous_subtype_val).subtype_mk fun z => z.2).prodMk
        (c2.comp continuous_subtype_val))).congr fun z => (hGs z.1 z.2).symm
    have h01 : ContinuousOn g₀ ({z : A | z.1.2 = 0} ∪ {z : A | z.1.2 = 1}) :=
      ((i₀.continuous.comp c1).continuousOn.congr fun z hz => hG0 z hz).union_of_isClosed
        (((i₁.continuous.comp (g.continuous.comp c1))).continuousOn.congr fun z hz => hG1 z hz)
        (isClosed_eq c2 continuous_const) (isClosed_eq c2 continuous_const)
    have := hS.union_of_isClosed h01 ((isClosed_boundary P).preimage c1)
      ((isClosed_eq c2 continuous_const).union (isClosed_eq c2 continuous_const))
    refine continuousOn_univ.1 (this.mono fun z _ => ?_)
    exact z.2
  obtain ⟨G, hG0, hG1, hGs⟩ : ∃ G : C(A, W), (∀ z : A, z.1.2 = 0 → G z = i₀ z.1.1) ∧
      (∀ z : A, z.1.2 = 1 → G z = i₁ (g z.1.1)) ∧
      ∀ (z : A) (h : z.1.1 ∈ P.boundary), G z = side (⟨_, h⟩, z.1.2) :=
    ⟨⟨g₀, hGc⟩, hG0, hG1, hGs⟩
  clear! g₀
  let F : C(A, W) := ⟨fun z => i₀ z.1.1, by fun_prop⟩
  have hbot : ∀ x hx, G ⟨(x, 0), hx⟩ = i₀ x := fun x hx => hG0 ⟨(x, 0), hx⟩ rfl
  have htop : ∀ x hx, G ⟨(x, 1), hx⟩ = i₁ (g x) := fun x hx => hG1 ⟨(x, 1), hx⟩ rfl
  have hwal : ∀ (q : P.boundary) s hx, G ⟨(q.1, s), hx⟩ = side (q, s) := fun q s hx =>
    hGs ⟨(q.1, s), hx⟩ q.2
  -- where the parts meet
  have hs0 : ∀ {q s x}, side (q, s) = i₀ x → s = 0 := fun {q s x} h => by
    obtain ⟨y, hy, hyx⟩ := hside0 ⟨mem_range_self _, ⟨x, h.symm⟩⟩
    exact (Prod.ext_iff.1 (hside.injective
      (hyx.symm.trans (h0 ⟨y, hy⟩).symm : side (q, s) = side (⟨y, hy⟩, 0)))).2
  have hs1 : ∀ {q s x}, side (q, s) = i₁ x → s = 1 := fun {q s x} h => by
    obtain ⟨y, hy, hyx⟩ := hside1 ⟨mem_range_self _, ⟨x, h.symm⟩⟩
    have e : side (q, s) = side (β.symm ⟨y, hy⟩, 1) := by
      rw [h1, β.apply_symm_apply]
      exact hyx.symm
    exact (Prod.ext_iff.1 (hside.injective e)).2
  have hGi : Injective G := fun z w (h : G z = G w) => by
    obtain ⟨⟨p, s⟩, hz⟩ := z
    obtain ⟨⟨q, t⟩, hw⟩ := w
    have hmid : ∀ {p : P.carrier} {s : I} (hz : (p, s) ∈ A), ¬ (s = 0 ∨ s = 1) →
        ∃ hp : p ∈ P.boundary, G ⟨(p, s), hz⟩ = side (⟨p, hp⟩, s) :=
      fun hz hn => ⟨hz.resolve_right hn, hGs _ _⟩
    refine Subtype.ext ?_
    by_cases hs : s = 0 ∨ s = 1 <;> by_cases ht : t = 0 ∨ t = 1
    · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
        (first | rw [hbot] at h | rw [htop] at h) <;>
        (first | rw [hbot] at h | rw [htop] at h)
      · exact Prod.ext (hi₀.injective h) rfl
      · exact absurd h (hdisj.ne_of_mem (mem_range_self _) (mem_range_self _))
      · exact absurd h.symm (hdisj.ne_of_mem (mem_range_self _) (mem_range_self _))
      · exact Prod.ext (g.injective (hi₁.injective h)) rfl
    · obtain ⟨hq, e⟩ := hmid hw ht
      rw [e] at h
      rcases hs with rfl | rfl
      · rw [hbot] at h
        exact absurd (.inl (hs0 h.symm)) ht
      · rw [htop] at h
        exact absurd (.inr (hs1 h.symm)) ht
    · obtain ⟨hp, e⟩ := hmid hz hs
      rw [e] at h
      rcases ht with rfl | rfl
      · rw [hbot] at h
        exact absurd (.inl (hs0 h)) hs
      · rw [htop] at h
        exact absurd (.inr (hs1 h)) hs
    · obtain ⟨hp, e⟩ := hmid hz hs
      obtain ⟨hq, e'⟩ := hmid hw ht
      rw [e, e'] at h
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hside.injective h)
      exact Prod.ext (congrArg Subtype.val e₁) e₂
  have hGr : range G = manifoldBoundary 3 W := by
    rw [hbd]
    refine Subset.antisymm (range_subset_iff.2 fun z => ?_) ?_
    · rcases z.2 with h | h | h
      · rw [hGs z h]
        exact .inl (.inr (mem_range_self _))
      · rw [hG0 z h]
        exact .inl (.inl (mem_range_self _))
      · rw [hG1 z h]
        exact .inr (mem_range_self _)
    · rintro _ ((⟨x, rfl⟩ | ⟨⟨q, s⟩, rfl⟩) | ⟨y, rfl⟩)
      · exact ⟨⟨(x, 0), .inr (.inl rfl)⟩, hbot x _⟩
      · exact ⟨⟨(q.1, s), .inl q.2⟩, hwal q s _⟩
      · exact ⟨⟨(g.symm y, 1), .inr (.inr rfl)⟩,
          (htop _ _).trans (congrArg i₁ (g.apply_symm_apply y))⟩
  -- the classes
  let κ₀ : ∀ z : A, Quotient (F z) (G z) := fun z =>
    if hz : z.1.2 = 0 then (Quotient.refl (F z)).cast rfl (hG0 z hz)
    else if hb : z.1.1 ∈ P.boundary then
      (columnClass side ⟨_, hb⟩ 0 z.1.2).cast (h0 ⟨_, hb⟩).symm (hGs z hb)
    else (κ' z.1.1).cast rfl (hG1 z ((z.2.resolve_left hb).resolve_left hz))
  have hκs : ∀ (z : A) (hb : z.1.1 ∈ P.boundary),
      κ₀ z = (columnClass side ⟨_, hb⟩ 0 z.1.2).cast (h0 ⟨_, hb⟩).symm (hGs z hb) := fun z hb => by
    by_cases hz : z.1.2 = 0
    · simp only [κ₀, dif_pos hz]
      obtain ⟨⟨p, t⟩, hpt⟩ := z
      obtain rfl : t = 0 := hz
      show _ = (columnClass side ⟨p, hb⟩ 0 0).cast _ _
      rw [columnClass_self, refl_cast (h0 ⟨p, hb⟩).symm]
      rfl
    · simp only [κ₀, dif_neg hz, dif_pos hb]
  have hκ1 : ∀ (z : A) (hz : z.1.2 = 1), κ₀ z = (κ' z.1.1).cast rfl (hG1 z hz) := fun z hz => by
    by_cases hb : z.1.1 ∈ P.boundary
    · rw [hκs z hb, hκw ⟨_, hb⟩, wallClass_eq_columnClass]
      obtain ⟨⟨p, t⟩, hpt⟩ := z
      obtain rfl : t = 1 := hz
      exact (Path.Homotopic.Quotient.cast_cast ..).symm
    · simp only [κ₀, dif_neg (show ¬ z.1.2 = 0 by rw [hz]; exact one_ne_zero), dif_neg hb]
  obtain ⟨κ, hκ0, hκ1, hκs⟩ : ∃ κ : ∀ z : A, Quotient (F z) (G z),
      (∀ (z : A) (hz : z.1.2 = 0), κ z = (Quotient.refl (F z)).cast rfl (hG0 z hz)) ∧
      (∀ (z : A) (hz : z.1.2 = 1), κ z = (κ' z.1.1).cast rfl (hG1 z hz)) ∧
      ∀ (z : A) (hb : z.1.1 ∈ P.boundary),
        κ z = (columnClass side ⟨_, hb⟩ 0 z.1.2).cast (h0 ⟨_, hb⟩).symm (hGs z hb) :=
    ⟨κ₀, fun z hz => dif_pos hz, hκ1, hκs⟩
  have hend : ∀ k : I, k = 0 ∨ k = 1 → ∀ {a b : A} (α : Path a b), (∀ u, (α u).1.2 = k) →
      ((Path.Homotopic.Quotient.mk α).map F).trans (κ b) =
        (κ a).trans ((Path.Homotopic.Quotient.mk α).map G) := fun k hk {a b} α hα => by
    have ha : a.1.2 = k := by simpa using hα 0
    have hb : b.1.2 = k := by simpa using hα 1
    rcases hk with rfl | rfl
    · rw [show (Path.Homotopic.Quotient.mk α).map G =
          ((Path.Homotopic.Quotient.mk α).map F).cast (hG0 a ha) (hG0 b hb) from
        congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => hG0 _ (hα u)))]
      rw [hκ0 a ha, hκ0 b hb]
      exact natural_cast_right (by rw [trans_refl, refl_trans]) _ _
    · rw [show (Path.Homotopic.Quotient.mk α).map G =
          (((Path.Homotopic.Quotient.mk α).map
              (⟨fun z : A => z.1.1, by fun_prop⟩ : C(A, P.carrier))).map
            (i₁.comp (g : C(P.carrier, Q.carrier)))).cast (hG1 a ha) (hG1 b hb) from
        congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => hG1 _ (hα u))),
        hκ1 a ha, hκ1 b hb]
      exact natural_cast_right (hκ' _ _ ((Path.Homotopic.Quotient.mk α).map
        (⟨fun z : A => z.1.1, by fun_prop⟩ : C(A, P.carrier)))) _ _
  have hvert : ∀ p ∈ P.boundary, ∀ {a b : A} (α : Path a b), (∀ u, (α u).1.1 = p) →
      ((Path.Homotopic.Quotient.mk α).map F).trans (κ b) =
        (κ a).trans ((Path.Homotopic.Quotient.mk α).map G) := fun p hp {a b} α hα => by
    obtain ⟨⟨pa, s⟩, hsa⟩ := a
    obtain ⟨⟨pb, t⟩, htb⟩ := b
    obtain rfl : pa = p := by simpa using hα 0
    obtain rfl : pb = pa := by simpa using hα 1
    let γ : Path s t :=
      { toFun := fun u => (α u).1.2
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hmem : ∀ u, (α u).1.1 ∈ P.boundary := fun u => (hα u).symm ▸ hp
    rw [show (Path.Homotopic.Quotient.mk α).map G =
        ((Path.Homotopic.Quotient.mk γ).map (column side ⟨pb, hp⟩)).cast
          (hwal ⟨pb, hp⟩ s hsa) (hwal ⟨pb, hp⟩ t htb) from
      congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => (hGs (α u) (hmem u)).trans
        (congrArg (fun q => side (q, (α u).1.2))
          (Subtype.ext (hα u) : (⟨_, hmem u⟩ : P.boundary) = ⟨pb, hp⟩)))),
      show (Path.Homotopic.Quotient.mk α).map F = .refl (i₀ pb) from
        congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => congrArg i₀ (hα u))),
      hκs ⟨(pb, s), hsa⟩ hp, hκs ⟨(pb, t), htb⟩ hp]
    exact refl_trans_cast (columnClass_trans side _ _) _ _ _
  -- rigidity
  let i : C(A, P.carrier × I) := ⟨Subtype.val, continuous_subtype_val⟩
  have := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) (N := P.carrier)
  have : PathConnectedSpace P.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨Θ⟩ := exists_boundaryPathIso_of_natural (i := i) (i' := G) (b := ContinuousMap.id A)
    (r := ⟨Prod.fst, continuous_fst⟩) (j := i₀) (fun x y => bijective_map_fst _ _)
    (fun x y => bijective_map_pathClasses i₀ hπ₀ _ _) κ fun x y α => by
      have h := rim_induction κ hend hvert α
      induction α using Path.Homotopic.Quotient.ind with | mk l => ?_
      exact h
  have : CompactSpace A := isCompact_iff_compactSpace.1 (isClosed_productRim P).isCompact
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P.carrier)
  have : Nonempty A := ⟨⟨(p₀, 0), .inr (.inl rfl)⟩⟩
  obtain ⟨H, hH, -⟩ := IsIrreducible.exists_homeomorph_of_boundaryPathIso hMi hW hMo hWo
    (IsEmbedding.subtypeVal : IsEmbedding i) (Subtype.range_coe.trans hMb.symm)
    (G.continuous.isClosedEmbedding hGi).isEmbedding hGr (b := Homeomorph.refl A) Θ
  exact hG ⟨g, H, fun x => (hH ⟨(x, 0), .inr (.inl rfl)⟩).trans (hbot x _),
    fun x => (hH ⟨(x, 1), .inr (.inr rfl)⟩).trans (htop x _), hg,
    fun p t => (hH ⟨(p.1, t), .inl p.2⟩).trans (hwal p t _)⟩

end Canon

end
