/-
A compact 3-manifold and its interior less finitely many points.
-/
import Canon.Lemmas.Ptolemy.InteriorVertices

/-!
# The interior less finitely many points

Let a space be embedded in a compact 3-manifold with image the interior less finitely many
points.  Every class of paths of the manifold between image points comes from the space, and
path transports of the space extend to the manifold: the manifold pushes into its interior, and
points do not disconnect balls of dimension three.

## Main results

* `Manifold.exists_map_eq_of_puncturedInterior`: classes of paths come from the space.
* `Manifold.exists_transport_eq_of_puncturedInterior`: path transports extend.
-/

noncomputable section

open Set Topology
open scoped Manifold

universe u v w

namespace Manifold

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {D : Set M} {X : Type v} [TopologicalSpace X]

omit [CompactSpace M] in
/-- Finitely many interior points as points of the interior with isolating neighbourhoods. -/
private lemma exists_puncture_nhds (hD : D.Finite) (hDi : ∀ x ∈ D, x ∉ (𝓡∂ 3).boundary M) :
    ∃ V : ↥(Subtype.val ⁻¹' D : Set ↥((𝓡∂ 3).boundary M)ᶜ) → Set ↥((𝓡∂ 3).boundary M)ᶜ,
      (∀ d, IsOpen (V d)) ∧ (∀ d, ↑d ∈ V d) ∧ (Pairwise fun d d' => Disjoint (V d) (V d')) ∧
        (∀ d, IsSimplyConnected (V d)) ∧ ∀ d, IsSimplyConnected (V d \ {↑d}) := by
  have hb : IsClosed ((𝓡∂ 3).boundary M) := by
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact TopManifold.isClosed_boundary_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  obtain ⟨V, hV, hm, hsub, hdisj, h1, h2⟩ :=
    Topology.exists_isolating_balls hD hb.isOpen_compl hDi hDi
  have himage : ∀ d : D, Subtype.val '' (Subtype.val ⁻¹' V d : Set ↥((𝓡∂ 3).boundary M)ᶜ) = V d :=
    fun d => by rw [Subtype.image_preimage_coe, inter_eq_right.2 (hsub d)]
  refine ⟨fun d => Subtype.val ⁻¹' V ⟨d.1.1, d.2⟩, fun d => (hV _).preimage continuous_subtype_val,
    fun d => hm _, fun d d' hne => (hdisj fun e => hne ?_).preimage _, fun d => ?_, fun d => ?_⟩
  · exact Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  · rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, himage]
    exact h1 _
  · rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, image_sdiff Subtype.val_injective,
      himage, image_singleton]
    exact h2 ⟨d.1.1, d.2⟩

variable {ι : C(X, M)} (hι : IsEmbedding ι)
  (hr : range ι = ((𝓡∂ 3).boundary M ∪ D)ᶜ)
include hι hr

omit [T2Space M] [CompactSpace M] hι in
private lemma notMem_of_range (x : X) : ι x ∉ (𝓡∂ 3).boundary M ∧ ι x ∉ D := by
  have h : ι x ∈ ((𝓡∂ 3).boundary M ∪ D)ᶜ := hr ▸ mem_range_self x
  exact ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩

omit [T2Space M] [CompactSpace M] in
/-- The inverse of the embedding on the interior less the points. -/
private lemma exists_inverse :
    ∃ φ : C(↥(Subtype.val ⁻¹' D : Set ↥((𝓡∂ 3).boundary M)ᶜ)ᶜ, X), ∀ x, ι (φ x) = x.1.1 := by
  let e := hι.toHomeomorph
  refine ⟨⟨fun x => e.symm ⟨x.1.1, by rw [hr]; exact fun h => h.elim x.1.2 x.2⟩, by fun_prop⟩,
    fun x => ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨x.1.1, _⟩) :)

/-- Every class of paths of the manifold between image points comes from the space. -/
theorem exists_map_eq_of_puncturedInterior (hD : D.Finite)
    (hDi : ∀ x ∈ D, x ∉ (𝓡∂ 3).boundary M) (p q : X)
    (η : Path.Homotopic.Quotient (ι p) (ι q)) :
    ∃ γ : Path p q, Path.Homotopic.Quotient.mk (γ.map ι.continuous) = η := by
  induction η using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨G, h0, h1, hB⟩ := (TetrahedralGluing.exists_push_and_collar (M := M)).1
  let i : C(↥((𝓡∂ 3).boundary M)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let push : C(M, ↥((𝓡∂ 3).boundary M)ᶜ) := ⟨fun x => ⟨G (x, 1), h1 x⟩,
    (G.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let F : (ContinuousMap.id M).Homotopy (i.comp push) :=
    { toFun := fun z => G (z.2, z.1)
      continuous_toFun := G.continuous.comp continuous_swap
      map_zero_left := h0
      map_one_left := fun _ => rfl }
  have htr : ∀ x : X, ∀ s, F.evalAt (ι x) s ∈ ((𝓡∂ 3).boundary M)ᶜ := fun x s =>
    hB _ (notMem_of_range hr x).1 s
  let l' := ((F.evalAt (ι p)).subtypeMk (htr p)).trans
    ((l.map push.continuous).trans ((F.evalAt (ι q)).subtypeMk (htr q)).symm)
  obtain ⟨V, hV, hm, hdisj, hsc, hps⟩ := exists_puncture_nhds hD hDi
  obtain ⟨l'', hl, hlD⟩ := l'.exists_homotopic_avoid
    (hD.isClosed.preimage continuous_subtype_val) hV hm hdisj hsc
    (fun d => (hps d).isPathConnected) (notMem_of_range hr p).2 (notMem_of_range hr q).2
  obtain ⟨φ, hφ⟩ := exists_inverse hι hr
  let γ : Path p q := ((l''.subtypeMk hlD).map φ.continuous).cast
    (hι.injective (hφ ⟨⟨ι p, (notMem_of_range hr p).1⟩, (notMem_of_range hr p).2⟩).symm)
    (hι.injective (hφ ⟨⟨ι q, (notMem_of_range hr q).1⟩, (notMem_of_range hr q).2⟩).symm)
  have hγ : γ.map ι.continuous = (l''.map i.continuous : Path (ι p) (ι q)) :=
    Path.ext (funext fun s => hφ ⟨l'' s, hlD s⟩)
  refine ⟨γ, ?_⟩
  rw [hγ]
  refine (Path.Homotopic.Quotient.eq.2 (hl.map i)).trans ?_
  have hl' : l'.map i.continuous =
      (F.evalAt (ι p)).trans (((l.map push.continuous).map i.continuous).trans
        (F.evalAt (ι q)).symm) := by
    simp only [l', Path.map_trans]
    rfl
  have hnat := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F l)
  rw [hl']
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hnat ⊢
  rw [show (l.map push.continuous).map i.continuous = l.map (i.comp push).continuous from
    Path.ext rfl]
  refine (Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans
    ((congrArg (fun v => Path.Homotopic.Quotient.trans v _) hnat.symm).trans ?_)
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- A path transport of the space extends to the manifold. -/
theorem exists_transport_eq_of_puncturedInterior (hD : D.Finite)
    (hDi : ∀ x ∈ D, x ∉ (𝓡∂ 3).boundary M) {K : Type w} [Group K] (P : PathTransport X K) :
    ∃ T : PathTransport M K, ∀ {p q : X} (γ : Path p q),
      T.toFun (γ.map ι.continuous) = P.toFun γ := by
  classical
  let Z : Set ↥((𝓡∂ 3).boundary M)ᶜ := Subtype.val ⁻¹' D
  obtain ⟨φ, hφ⟩ := exists_inverse hι hr
  obtain ⟨V, hV, hm, hdisj, -, hps⟩ := exists_puncture_nhds hD hDi
  let P' : PathTransport ↥(Zᶜ) K :=
    { toFun := fun γ => P.toFun (γ.map φ.continuous)
      map_trans := fun γ γ' => by rw [Path.map_trans, P.map_trans]
      map_homotopic := fun hγ => P.map_homotopic (hγ.map φ) }
  obtain ⟨T₀, hT₀⟩ := PathTransport.exists_comap_compl_eq
    (hD.isClosed.preimage continuous_subtype_val) hV hm hdisj hps P'
  obtain ⟨G, h0, h1, hB⟩ := (TetrahedralGluing.exists_push_and_collar (M := M)).1
  let push : C(M, ↥((𝓡∂ 3).boundary M)ᶜ) := ⟨fun x => ⟨G (x, 1), h1 x⟩,
    (G.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let i : C(↥((𝓡∂ 3).boundary M)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let F : (ContinuousMap.id ↥((𝓡∂ 3).boundary M)ᶜ).Homotopy (push.comp i) :=
    { toFun := fun z => ⟨G (z.2.1, z.1), hB _ z.2.2 _⟩
      continuous_toFun := (G.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk
        continuous_fst)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 x.1)
      map_one_left := fun _ => rfl }
  let k : M → K := fun x => if hx : x ∈ ((𝓡∂ 3).boundary M)ᶜ then
    (T₀.toFun (F.evalAt ⟨x, hx⟩))⁻¹ else 1
  refine ⟨(T₀.comap push).gauge k, fun {p q} γ => ?_⟩
  let ι' : C(X, ↥((𝓡∂ 3).boundary M)ᶜ) :=
    ⟨fun x => ⟨ι x, (notMem_of_range hr x).1⟩, ι.continuous.subtype_mk _⟩
  have hz : ∀ x, ι' x ∉ Z := fun x => (notMem_of_range hr x).2
  have hF := T₀.map_homotopic (Path.Homotopic.map_trans_evalAt F (γ.map ι'.continuous))
  rw [T₀.map_trans, T₀.map_trans] at hF
  have hk : ∀ x, k (ι x) = (T₀.toFun (F.evalAt (ι' x)))⁻¹ := fun x =>
    dif_pos (notMem_of_range hr x).1
  have hP : T₀.toFun (γ.map ι'.continuous) = P.toFun γ := by
    have h2 := congrArg (fun T : PathTransport ↥(Zᶜ) K =>
      T.toFun (γ.map (ι'.continuous.subtype_mk hz))) hT₀
    refine ((T₀.toFun_congr _ _ fun _ => rfl).trans h2).trans (P.toFun_congr _ _ fun s => ?_)
    exact hι.injective (hφ _)
  rw [PathTransport.gauge_toFun, hk, hk, inv_inv, ← hP]
  have hmid : (T₀.comap push).toFun (γ.map ι.continuous) =
      T₀.toFun ((γ.map ι'.continuous).map (push.comp i).continuous) :=
    T₀.toFun_congr _ _ fun _ => rfl
  have hid : T₀.toFun ((γ.map ι'.continuous).map
      (ContinuousMap.id ↥((𝓡∂ 3).boundary M)ᶜ).continuous) = T₀.toFun (γ.map ι'.continuous) :=
    T₀.toFun_congr _ _ fun _ => rfl
  rw [hid] at hF
  rw [hmid, ← hF, mul_inv_cancel_right]

end Manifold

end
