/-
The map of the tree induced by two isomorphisms that match the vertices and darts alike.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Iso.Basic
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Tree

/-!
# Relative automorphisms on the tree of a graph of groups

An automorphism of the group of a graph of groups that carries each vertex group and each dart to
conjugates, by one element for each vertex, moves the tree.  On an edge of a dart whose subgroup
it carries by a conjugation it is the translation by one element, which also gives the
automorphism on the stabiliser of the edge.  Two isomorphisms of graphs of groups with one map of
the vertices and of the darts give such an automorphism; its edges are translated where the two
maps of the dart's subgroup differ by a conjugation in the subgroup.

## Main results

* `LowDimensionalTopology.GraphGroup.exists_treeMap`.
* `LowDimensionalTopology.GraphGroup.Iso.exists_relative`.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup

universe u

variable {K : Type u} [_root_.Group K] {V D : Type} (Γ : GraphGroup K V D)

/-- Two cosets at one vertex, compared. -/
theorem vertex_mk_eq {v : V} {x y : Γ.Group} (h : x⁻¹ * y ∈ (Γ.vert v).range) :
    (⟨v, (x : Γ.Group)⟩ : Γ.Vertex) = ⟨v, (y : Γ.Group)⟩ :=
  Γ.vertex_eq_iff.2 ⟨rfl, h⟩

/-- **An automorphism that keeps vertex groups and darts up to conjugation moves the tree**, and
is a translation on every edge at whose dart it is a conjugation. -/
theorem exists_treeMap (α : Γ.Group ≃* Γ.Group) (k : V → Γ.Group)
    (hv : ∀ v g, g ∈ (Γ.vert v).range ↔ (k v)⁻¹ * α g * k v ∈ (Γ.vert v).range)
    (hd : ∀ d, ∃ u ∈ (Γ.vert (Γ.src d)).range, ∃ w ∈ (Γ.vert (Γ.tgt d)).range,
      α (Γ.dart d) = k (Γ.src d) * (u * Γ.dart d * w) * (k (Γ.tgt d))⁻¹) :
    ∃ σ : Γ.Vertex ≃ Γ.Vertex,
      (∀ (g : Γ.Group) a, σ (g • a) = α g • σ a) ∧
      (∀ a b, Γ.tree.Adj (σ a) (σ b) ↔ Γ.tree.Adj a b) ∧ (∀ a, (σ a).1 = a.1) ∧
      ∀ d z, z⁻¹ * k (Γ.src d) ∈ (Γ.vert (Γ.src d)).range →
        (z * Γ.dart d)⁻¹ * α (Γ.dart d) * k (Γ.tgt d) ∈ (Γ.vert (Γ.tgt d)).range →
        (∀ a (ha : a ∈ Γ.edge d), α (Γ.vert _ ⟨a, Γ.edge_le d ha⟩) =
          z * Γ.vert _ ⟨a, Γ.edge_le d ha⟩ * z⁻¹) →
        ∀ y : Γ.Group, ∃ k' : Γ.Group,
          σ ⟨Γ.src d, (y : Γ.Group)⟩ = k' • (⟨Γ.src d, (y : Γ.Group)⟩ : Γ.Vertex) ∧
          σ ⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ =
            k' • (⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ : Γ.Vertex) ∧
          ∀ g : Γ.Group, g • (⟨Γ.src d, (y : Γ.Group)⟩ : Γ.Vertex) = ⟨Γ.src d, (y : Γ.Group)⟩ →
            g • (⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ : Γ.Vertex) =
              ⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ → α g = k' * g * k'⁻¹ := by
  let f : Γ.Vertex → Γ.Vertex := fun a => ⟨a.1, (α a.2.out * k a.1 : Γ.Group)⟩
  have hf : ∀ v (g : Γ.Group), f ⟨v, (g : Γ.Group)⟩ = ⟨v, (α g * k v : Γ.Group)⟩ := fun v g => by
    obtain ⟨⟨c, hc⟩, he⟩ := QuotientGroup.mk_out_eq_mul (Γ.vert v).range g
    refine Γ.vertex_mk_eq ?_
    simp only [he, map_mul]
    have := (Γ.vert v).range.inv_mem ((hv v c).1 hc)
    simpa [mul_assoc] using this
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun ⟨v, x⟩ => ?_⟩
    · rintro ⟨v, x⟩ ⟨w, y⟩ h
      induction x using QuotientGroup.induction_on with | H x =>
      induction y using QuotientGroup.induction_on with | H y =>
      rw [hf, hf, Γ.vertex_eq_iff] at h
      obtain ⟨rfl, h⟩ := h
      refine Γ.vertex_mk_eq ((hv v _).2 ?_)
      rw [map_mul, map_inv]
      simpa [mul_assoc] using h
    · induction x using QuotientGroup.induction_on with | H x =>
      refine ⟨⟨v, (α.symm (x * (k v)⁻¹) : Γ.Group)⟩, ?_⟩
      rw [hf, α.apply_symm_apply, inv_mul_cancel_right]
  have hdart : ∀ d (g : Γ.Group), ∃ y : Γ.Group,
      f ⟨Γ.src d, (g : Γ.Group)⟩ = ⟨Γ.src d, (y : Γ.Group)⟩ ∧
      f ⟨Γ.tgt d, (g * Γ.dart d : Γ.Group)⟩ = ⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ := fun d g => by
    obtain ⟨u, hu, w, hw, he⟩ := hd d
    refine ⟨α g * k (Γ.src d) * u, ?_, ?_⟩
    · rw [hf]; exact Γ.vertex_mk_eq (by simpa [mul_assoc] using hu)
    · rw [hf, map_mul, he]
      refine Γ.vertex_mk_eq ?_
      simpa [mul_assoc] using inv_mem hw
  refine ⟨Equiv.ofBijective f hbij, fun g ⟨v, x⟩ => ?_, fun a b => ⟨fun h => ?_, fun h => ?_⟩,
    fun a => rfl, fun d z hz hz' hedge y => ?_⟩
  · induction x using QuotientGroup.induction_on with | H x =>
    show f ⟨v, ((g * x : Γ.Group) : Γ.Group)⟩ = α g • f ⟨v, (x : Γ.Group)⟩
    rw [hf, hf, map_mul, mul_assoc]
    rfl
  · obtain ⟨d, y, ha, hb⟩ := Γ.tree_adj_iff.1 h
    obtain ⟨u, hu, w, hw, he⟩ := hd d
    set g := α.symm (y * u⁻¹ * (k (Γ.src d))⁻¹) with hg
    refine Γ.tree_adj_iff.2 ⟨d, g, hbij.1 (ha.trans ?_), hbij.1 (hb.trans ?_)⟩
    · rw [hf, hg, α.apply_symm_apply]
      exact Γ.vertex_mk_eq (by simpa [mul_assoc] using inv_mem hu)
    · rw [hf, map_mul, he, hg, α.apply_symm_apply]
      exact Γ.vertex_mk_eq (by simpa [mul_assoc] using hw)
  · obtain ⟨d, g, rfl, rfl⟩ := Γ.tree_adj_iff.1 h
    obtain ⟨y, h1, h2⟩ := hdart d g
    exact Γ.tree_adj_iff.2 ⟨d, y, h1, h2⟩
  · refine ⟨α y * z * y⁻¹, ?_, ?_, fun g h1 h2 => ?_⟩
    · show f ⟨Γ.src d, (y : Γ.Group)⟩ = ⟨Γ.src d, (α y * z * y⁻¹ * y : Γ.Group)⟩
      rw [hf]
      exact Γ.vertex_mk_eq (by simpa [mul_assoc] using inv_mem hz)
    · show f ⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ =
        ⟨Γ.tgt d, (α y * z * y⁻¹ * (y * Γ.dart d) : Γ.Group)⟩
      rw [hf, map_mul]
      exact Γ.vertex_mk_eq (by simpa [mul_assoc] using inv_mem hz')
    · obtain ⟨-, hmem⟩ := Γ.vertex_eq_iff.1 h1
      obtain ⟨a, ha⟩ : (g * y)⁻¹ * y ∈ (Γ.vert (Γ.src d)).range := hmem
      have hg : g = y * Γ.vert _ a⁻¹ * y⁻¹ := by rw [map_inv, ha]; group
      subst hg
      have hm : a⁻¹.1 ∈ Γ.edge d := by
        have h3 : (⟨Γ.tgt d, (y * Γ.vert _ a⁻¹ * y⁻¹ * (y * Γ.dart d) : Γ.Group)⟩ : Γ.Vertex) =
            ⟨Γ.tgt d, (y * Γ.vertOf (Γ.src d) 1 * Γ.dart d : Γ.Group)⟩ := by
          rw [Γ.vertOf_one, mul_one]; exact h2
        rw [show y * Γ.vert _ a⁻¹ * y⁻¹ * (y * Γ.dart d) =
            y * Γ.vertOf (Γ.src d) (a⁻¹).1 * Γ.dart d by
          rw [Γ.vertOf_mem (a⁻¹).2]; group] at h3
        simpa using (Γ.dart_coset_eq_iff y (a⁻¹).2 (one_mem _)).1 h3
      rw [map_mul, map_mul, map_inv α,
        show Γ.vert _ a⁻¹ = Γ.vert _ ⟨a⁻¹.1, Γ.edge_le d hm⟩ from rfl, hedge _ hm]
      group

namespace Iso

variable {Γ} {K' : Type u} [_root_.Group K'] {V' D' : Type} {Γ' : GraphGroup K' V' D'}

/-- **Two isomorphisms with one map of vertices and darts move the tree against each other.** -/
theorem exists_relative (I I' : Iso Γ Γ') (hV : ∀ v, I'.vertexEquiv v = I.vertexEquiv v)
    (hD : ∀ d, I'.dartEquiv d = I.dartEquiv d) (e e' : Γ.Group ≃* Γ'.Group)
    (x x' : V → Γ'.Group)
    (hx : ∀ v a, e (Γ.vert v a) = x v * Γ'.vert _ (I.grpEquiv v a) * (x v)⁻¹)
    (hxd : ∀ d, e (Γ.dart d) = x (Γ.src d) * I.dartValue d * (x (Γ.tgt d))⁻¹)
    (hx' : ∀ v a, e' (Γ.vert v a) = x' v * Γ'.vert _ (I'.grpEquiv v a) * (x' v)⁻¹)
    (hxd' : ∀ d, e' (Γ.dart d) = x' (Γ.src d) * I'.dartValue d * (x' (Γ.tgt d))⁻¹) :
    ∃ σ : Γ.Vertex ≃ Γ.Vertex,
      (∀ (g : Γ.Group) a, σ (g • a) = (e'.trans e.symm) g • σ a) ∧
      (∀ a b, Γ.tree.Adj (σ a) (σ b) ↔ Γ.tree.Adj a b) ∧ (∀ a, (σ a).1 = a.1) ∧
      ∀ d, ∀ p ∈ Γ'.edge (I.dartEquiv d),
        (∀ a (ha : a ∈ Γ.edge d),
          (I'.conj d)⁻¹ * I'.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * I'.conj d =
            p * ((I.conj d)⁻¹ * I.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * I.conj d) * p⁻¹) →
        ∀ y : Γ.Group, ∃ k' : Γ.Group,
          σ ⟨Γ.src d, (y : Γ.Group)⟩ = k' • (⟨Γ.src d, (y : Γ.Group)⟩ : Γ.Vertex) ∧
          σ ⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ =
            k' • (⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ : Γ.Vertex) ∧
          ∀ g : Γ.Group, g • (⟨Γ.src d, (y : Γ.Group)⟩ : Γ.Vertex) = ⟨Γ.src d, (y : Γ.Group)⟩ →
            g • (⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ : Γ.Vertex) =
              ⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ →
            (e'.trans e.symm) g = k' * g * k'⁻¹ := by
  -- elements of the groups of the images, for one isomorphism
  have hback : ∀ v (b : Γ'.grp (I.vertexEquiv v)),
      e.symm (x v * Γ'.vert _ b * (x v)⁻¹) ∈ (Γ.vert v).range := fun v b =>
    ⟨(I.grpEquiv v).symm b, e.injective (by
      rw [e.apply_symm_apply, hx, (I.grpEquiv v).apply_symm_apply])⟩
  have hmove : ∀ v (b : Γ'.grp (I'.vertexEquiv v)), ∃ b₀ : Γ'.grp (I.vertexEquiv v),
      Γ'.vert _ b = Γ'.vert _ b₀ := fun v b =>
    ⟨⟨b, (congrArg Γ'.grp (hV v)).le b.2⟩, vert_congr (hV v) rfl⟩
  have hmove' : ∀ v (b : Γ'.grp (I.vertexEquiv v)), ∃ b₀ : Γ'.grp (I'.vertexEquiv v),
      Γ'.vert _ b = Γ'.vert _ b₀ := fun v b =>
    ⟨⟨b, (congrArg Γ'.grp (hV v)).ge b.2⟩, vert_congr (hV v).symm rfl⟩
  let k : V → Γ.Group := fun v => e.symm (x' v * (x v)⁻¹)
  have hv : ∀ v g, g ∈ (Γ.vert v).range ↔
      (k v)⁻¹ * (e'.trans e.symm) g * k v ∈ (Γ.vert v).range := fun v g => by
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hmove v (I'.grpEquiv v a)
      convert hback v b using 1
      simp only [k]
      apply e.injective
      simp only [MulEquiv.trans_apply, map_mul, map_inv, e.apply_symm_apply, hx', hb]
      group
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := hmove' v (I.grpEquiv v a)
      refine ⟨(I'.grpEquiv v).symm b, e'.injective ?_⟩
      have h5 := congrArg e ha
      simp only [k, MulEquiv.trans_apply, map_mul, map_inv, e.apply_symm_apply, hx, hb] at h5
      rw [hx', (I'.grpEquiv v).apply_symm_apply]
      have h6 := congrArg (fun t => x' v * (x v)⁻¹ * t * (x v * (x' v)⁻¹)) h5
      simpa [mul_assoc] using h6
  have hd : ∀ d, ∃ u ∈ (Γ.vert (Γ.src d)).range, ∃ w ∈ (Γ.vert (Γ.tgt d)).range,
      (e'.trans e.symm) (Γ.dart d) = k (Γ.src d) * (u * Γ.dart d * w) * (k (Γ.tgt d))⁻¹ :=
      fun d => by
    obtain ⟨s₀, hs₀⟩ := hmove _ (I'.conjAt d)
    obtain ⟨r₀, hr₀⟩ := hmove (Γ.tgt d) (I'.conjAt (Γ.rev d))
    refine ⟨_, hback (Γ.src d) (s₀ * (I.conjAt d)⁻¹), _,
      hback (Γ.tgt d) (I.conjAt (Γ.rev d) * r₀⁻¹), e.injective ?_⟩
    simp only [k, MulEquiv.trans_apply, map_mul, map_inv, e.apply_symm_apply, hxd, hxd',
      Iso.dartValue, hD, ← hs₀, ← hr₀, Γ.src_rev]
    group
  obtain ⟨σ, h1, h2, h3, h4⟩ := Γ.exists_treeMap (e'.trans e.symm) k hv hd
  refine ⟨σ, h1, h2, h3, fun d p hp hpa y => ?_⟩
  let s := Γ'.vert _ (I.conjAt d)
  let r := Γ'.vert _ (I.conjAt (Γ.rev d))
  let s' := Γ'.vert _ (I'.conjAt d)
  let r' := Γ'.vert _ (I'.conjAt (Γ.rev d))
  obtain ⟨s₀, hs₀⟩ := hmove _ (I'.conjAt d)
  obtain ⟨r₀, hr₀⟩ := hmove (Γ.tgt d) (I'.conjAt (Γ.rev d))
  let P := Γ'.vert _ (⟨p, Γ'.edge_le _ hp⟩ : Γ'.grp (Γ'.src (I.dartEquiv d)))
  have hP : ∃ b : Γ'.grp (I.vertexEquiv (Γ.src d)), P = Γ'.vert _ b :=
    ⟨⟨p, (congrArg Γ'.grp (I.src_eq d)).le (Γ'.edge_le _ hp)⟩, vert_congr (I.src_eq d) rfl⟩
  obtain ⟨b, hb⟩ := hP
  refine h4 d (e.symm (x' (Γ.src d) * (s' * P * s⁻¹) * (x (Γ.src d))⁻¹)) ?_ ?_ ?_ y
  · have := hback _ (s₀ * b * (I.conjAt d)⁻¹)⁻¹
    rw [map_inv (Γ'.vert _), map_mul (Γ'.vert _), map_mul (Γ'.vert _), map_inv (Γ'.vert _), ← hs₀,
      ← hb] at this
    rw [← map_inv e.symm, ← map_mul]
    simpa [s, s', mul_assoc] using this
  · obtain ⟨c, hc⟩ : ∃ c : Γ'.grp (I.vertexEquiv (Γ.tgt d)),
        Γ'.vert _ (⟨_, Γ'.tr_mem_grp hp⟩ : Γ'.grp (Γ'.tgt (I.dartEquiv d))) = Γ'.vert _ c :=
      ⟨⟨_, (congrArg Γ'.grp (I.tgt_eq d)).le (Γ'.tr_mem_grp hp)⟩, vert_congr (I.tgt_eq d) rfl⟩
    have hrel := Γ'.vert_mul_dart hp
    rw [hc] at hrel
    have hq : Γ'.dart (I.dartEquiv d) * (Γ'.vert _ c)⁻¹ = P⁻¹ * Γ'.dart (I.dartEquiv d) := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
      exact hrel
    have := hback (Γ.tgt d) (I.conjAt (Γ.rev d) * c⁻¹ * r₀⁻¹)
    rw [map_mul (Γ'.vert _), map_mul (Γ'.vert _), map_inv (Γ'.vert _), map_inv (Γ'.vert _),
      ← hr₀] at this
    rw [show (e'.trans e.symm) (Γ.dart d) = e.symm (e' (Γ.dart d)) from rfl]
    rw [← e.symm_apply_apply (Γ.dart d), ← map_mul, ← map_inv e.symm, ← map_mul, ← map_mul,
      e.symm_apply_apply]
    convert this using 2
    rw [hxd, hxd', Iso.dartValue, Iso.dartValue, hD]
    have hq' : (Γ'.vert _ c)⁻¹ = (Γ'.dart (I.dartEquiv d))⁻¹ * P⁻¹ * Γ'.dart (I.dartEquiv d) := by
      rw [mul_assoc, ← hq, inv_mul_cancel_left]
    simp only [s, s', hq']
    group
  · intro a ha
    apply e.injective
    simp only [MulEquiv.trans_apply, e.apply_symm_apply, map_mul, map_inv, hx, hx']
    obtain ⟨a₀, ha₀⟩ := hmove _ (I'.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩)
    have key : Γ'.vert _ (I'.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩) = s' * P * s⁻¹ *
        Γ'.vert _ (I.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩) * (s' * P * s⁻¹)⁻¹ := by
      simp only [s', hs₀, hb, s, ← map_inv, ← map_mul]
      refine vert_congr (hV _) ?_
      have hval : ∀ {u v : V'} (a : Γ'.grp u) (b : Γ'.grp v), u = v →
          Γ'.vert u a = Γ'.vert v b → (a : K') = b := fun a b huv h => by
        subst huv
        exact congrArg Subtype.val (Γ'.vert_injective _ h)
      have hs : (s₀ : K') = I'.conj d := (hval _ _ (hV _).symm hs₀.symm)
      have hb' : (b : K') = p := hval _ _ (I.src_eq d).symm hb.symm
      have h5 : (I'.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩ : K') = I'.conj d *
          ((I'.conj d)⁻¹ * I'.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * I'.conj d) *
          (I'.conj d)⁻¹ := by group
      rw [h5, hpa a ha]
      simp [hs, hb', conjAt, mul_assoc]
    rw [key]
    group

end Iso

end LowDimensionalTopology.GraphGroup
