/-
The genus of the bodies of a cluster tree of branch values.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.GenusSum
import Canon.Lemmas.StableMappingClass.Moduli.Compact.TreeEnds

/-!
# The genus of the bodies of a cluster tree

The caps of a cluster tree are the ends at infinity of the largest body and the ends at children
with one point.  At a member where the tree separates their pieces are discs round all the poles
and all the critical points of the function, so they count the genus of the curve; the bodies are
counted by their children and ends.  With one node for every end at infinity of a smaller body
the genera of the bodies add up to the genus of the curve.

## Main results

* `StableMappingClass.Moduli.ClusterBodies.exists_caps`: the caps by the labels of the points.
* `StableMappingClass.Moduli.IsBranchedFamily.genus_count_of_caps`: the genus of the curve.
* `StableMappingClass.Moduli.IsBranchedFamily.genus_count_of_clusterBodies`: that of the bodies.
-/

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

open Cluster

variable {α : Type*} {g n m : ℕ} {D : α → StableNodalCurve g n} {f : ∀ a, (D a).carrier → ℂ}
  {P : ∀ a, Finset (D a).carrier} {z : Fin m → α → ℂ} {d : ℕ} {l : Ultrafilter α} {δ : ℝ}

namespace ClusterBodies

variable (B : ClusterBodies D f P z d l δ)

/-- No end is on both sides of a neck. -/
theorem IsUpperEnd.not_isLowerEnd {s : B.End} (h : B.IsUpperEnd s) : ¬B.IsLowerEnd s := fun h' => by
  obtain ⟨T, hT, -⟩ := h
  exact Option.some_ne_none T (hT.symm.trans h'.1)

/-- **The caps.**  Every point lies alone in the child `{i}` of one body; with infinity of the
largest body these labels index the caps: the ends on neither side of a neck. -/
theorem exists_caps (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hm : 1 < m) :
    ∃ (S : Option (Fin m) → Body l z) (T : ∀ e, Option (children l z (S e).1)),
      ((S none).1 = Finset.univ ∧ T none = none) ∧
      (∀ i, ∃ U : children l z (S (some i)).1, T (some i) = some U ∧ U.1 = {i}) ∧
      Nat.card B.End = Nat.card (Σ e, {b // B.label (S e) b = T e}) +
        (Nat.card {s // B.IsUpperEnd s} + Nat.card {s // B.IsLowerEnd s}) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hone : ∀ i : Fin m, ({i} : Finset (Fin m)) ≠ Finset.univ := fun i he => by
    have := congrArg Finset.card he
    simp at this
    omega
  choose par hpc hp1 hpm using fun i : Fin m =>
    exists_mem_children hz (isCluster_singleton (z := z) (l := l) i) (hone i)
  set top : Body l z :=
    ⟨Finset.univ, isCluster_univ, by rw [Finset.card_univ, Fintype.card_fin]; exact hm⟩
  let S : Option (Fin m) → Body l z := fun e => e.elim top fun i => ⟨par i, hpc i, hp1 i⟩
  let T : ∀ e, Option (children l z (S e).1) := fun e =>
    match e with
    | none => none
    | some i => some ⟨{i}, hpm i⟩
  refine ⟨S, T, ⟨rfl, rfl⟩, fun i => ⟨⟨{i}, hpm i⟩, rfl, rfl⟩, ?_⟩
  let capEnd : (Σ e, {b // B.label (S e) b = T e}) → B.End := fun x => ⟨S x.1, x.2.1⟩
  have hinj : Injective capEnd := by
    have key : ∀ (e : Option (Fin m)) (s : B.End), (∃ b : {b // B.label (S e) b = T e},
        s = ⟨S e, b.1⟩) → (B.label s.1 s.2).map (fun U => U.1) = e.map fun i => {i} := by
      rintro (_ | i) s ⟨⟨b, hb⟩, rfl⟩ <;> simp [hb, T]
    rintro ⟨e, b⟩ ⟨e', b'⟩ h
    obtain rfl : e = e' :=
      Option.map_injective Finset.singleton_injective
        (((key e _ ⟨b, rfl⟩).symm).trans ((key e' _ ⟨b', h⟩)))
    simp only [capEnd, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
    rw [Subtype.ext h]
  have hrange : range capEnd = {s | ¬(B.IsUpperEnd s ∨ B.IsLowerEnd s)} := by
    ext s
    constructor
    · rintro ⟨⟨_ | i, b, hb⟩, rfl⟩ (⟨U, hU, hcard⟩ | hlow)
      · exact Option.some_ne_none U (hU.symm.trans hb)
      · exact hlow.2 rfl
      · obtain rfl : U = ⟨{i}, hpm i⟩ := Option.some_injective _ (hU.symm.trans hb)
        simp at hcard
      · exact Option.some_ne_none _ (hb.symm.trans hlow.1)
    · intro hs
      simp only [mem_ofPred, not_or] at hs
      obtain ⟨⟨A, hA, hAcard⟩, b⟩ := s
      cases hlab : B.label ⟨A, hA, hAcard⟩ b with
      | none =>
        obtain rfl : A = Finset.univ := by
          by_contra hne
          exact hs.2 ⟨hlab, hne⟩
        exact ⟨⟨none, b, hlab⟩, rfl⟩
      | some U =>
        obtain ⟨hUc, -, hUi⟩ := isCluster_of_mem_children hz hA hAcard U.2
        obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (le_antisymm
          (not_lt.1 fun h => hs.1 ⟨U, hlab, h⟩) (Finset.card_pos.2 hUc.1))
        obtain ⟨hpcl, hpss, hpi⟩ := isCluster_of_mem_children hz (hpc i) (hp1 i) (hpm i)
        have hiA : i ∈ A := (isCluster_of_mem_children hz hA hAcard U.2).2.1.subset (by simp [hi])
        obtain rfl : A = par i := eq_of_child_eq_child hz hA (hpc i) hAcard (hp1 i) hiA
          (hpss.subset (Finset.mem_singleton_self i))
          (((hUi i (by simp [hi])).trans hi).trans (hpi i (Finset.mem_singleton_self i)).symm)
        exact ⟨⟨some i, b, hlab.trans (congrArg some (Subtype.ext hi))⟩, rfl⟩
  have hcard : Nat.card (Σ e, {b // B.label (S e) b = T e}) =
      Nat.card {s // ¬(B.IsUpperEnd s ∨ B.IsLowerEnd s)} := by
    rw [← Nat.card_range_of_injective hinj, hrange]
    rfl
  have hor : Nat.card {s // B.IsUpperEnd s ∨ B.IsLowerEnd s} =
      Nat.card {s // B.IsUpperEnd s} + Nat.card {s // B.IsLowerEnd s} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (subtypeOrEquiv _ _ (disjoint_left.2 fun s h h' =>
      IsUpperEnd.not_isLowerEnd B h h'))
  rw [hcard, ← hor, ← Nat.card_sum]
  exact (Nat.card_congr ((Equiv.sumComm _ _).trans
    (Equiv.sumCompl fun s => B.IsUpperEnd s ∨ B.IsLowerEnd s))).symm

end ClusterBodies

/-- **The genus of the curve, from the caps**: twice it less two is the number of points less
one, times the sheets, less the caps. -/
theorem IsBranchedFamily.genus_count_of_caps (hf : IsBranchedFamily D f P z d)
    (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hm : 1 < m) (hδ : 0 < δ)
    (hδ' : δ < 1 / 4)
    (hsep : ∀ (S : Finset (Fin m)) (i j : Fin m),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖)
    (B : ClusterBodies D f P z d l δ) {S : Option (Fin m) → Body l z}
    {T : ∀ e, Option (children l z (S e).1)} (hnone : (S none).1 = Finset.univ ∧ T none = none)
    (hsome : ∀ i, ∃ U : children l z (S (some i)).1, T (some i) = some U ∧ U.1 = {i}) :
    2 * (g : ℤ) - 2 = ((m : ℤ) - 1) * d - Nat.card (Σ e, {b // B.label (S e) b = T e}) := by
  classical
  have : NeZero m := ⟨by omega⟩
  obtain ⟨a, hsa, hmap⟩ := ((eventually_isSeparated hz hm hδ hδ' hsep d).and
    (eventually_all.2 fun S : Body l z => B.eventually_map S 1 one_pos)).exists
  choose U hU hU1 using hsome
  -- the parts of the caps and the values at their ends
  set c₀ : ℂ := center z (S none).1 a
  let p : Fin m → ℂ := fun i => z i a - c₀
  let ρ : Fin m → ℝ := fun i => δ * radius z (S (some i)).1 a
  set R : ℝ := radius z (S none).1 a / δ
  have hrad : ∀ e, 0 < radius z (S e).1 a := fun e => hsa.radius_pos _ (S e).2.1 (S e).2.2
  have hρ : ∀ i, 0 < ρ i := fun i => mul_pos hδ (hrad _)
  have hR : 0 < R := div_pos (hrad none) hδ
  let V : Option (Fin m) → Set (D a).carrier := fun e => e.elim
    {y | y ∈ P a ∨ f a y ∉ zone z δ (S none).1 a}
    fun i => {y | y ∉ P a ∧ f a y ∈ neck z δ (S (some i)).1 {i} a}
  have hchild : ∀ i, ({i} : Finset (Fin m)) ∈ children l z (S (some i)).1 := fun i =>
    hU1 i ▸ (U i).2
  -- the discs
  have hpieces : ∀ e, ∃ Γ : {b // B.label (S e) b = T e} → ℂ → (D a).carrier,
      (∀ b, ∀ u ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Γ b) u) ∧
      (∀ b, InjOn (Γ b) (ball 0 1)) ∧ Pairwise (Disjoint on fun b => Γ b '' ball 0 1) ∧
      ⋃ b, Γ b '' ball 0 1 = V e ∧
      ∀ b, ∀ u ∈ ring 0 1, Γ b u ∉ P a ∧
        f a (Γ b u) - c₀ = endValue p ρ R e (u ^ B.deg (S e) b.1) ∧
        ∀ i, e = some i → f a (Γ b u) ≠ z i a := by
    intro e
    have hb := (hmap (S e)).1
    have hu0 : ∀ (b : {b // B.label (S e) b = T e}) (u : ℂ), u ∈ ring 0 1 →
        u ^ B.deg (S e) b.1 ≠ 0 := fun b u hu => pow_ne_zero _ (norm_pos_iff.1 hu.1)
    cases e with
    | none =>
      obtain ⟨Γ, h1, h2, h3, h4, h5, -⟩ := hf.exists_root_pieces hm hδ hsa hnone.1 hb
        (B.deg_mem _) (fun b => (B.chart_mem _ b).2) (B.chart_disjoint _) (B.sum_deg _)
      have hmove : ∀ b : {b // B.label (S none) b = T none}, B.label (S none) b.1 = none :=
        fun b => b.2.trans hnone.2
      refine ⟨fun b => Γ ⟨b.1, hmove b⟩, fun b => h2 _, fun b => h3 _, fun b b' hne =>
        h4 fun h => hne (Subtype.ext (congrArg Subtype.val h :)), ?_, fun b u hu => ?_⟩
      · refine Subset.antisymm (iUnion_subset fun b => ?_) fun y hy => ?_
        · exact (subset_iUnion (fun b => Γ b '' ball 0 1) _).trans h5.subset
        · obtain ⟨⟨b, hb'⟩, hy'⟩ := mem_iUnion.1 (h5.symm.subset hy)
          exact mem_iUnion.2 ⟨⟨b, hb'.trans hnone.2.symm⟩, hy'⟩
      · obtain ⟨hP, hval⟩ := (h1 ⟨b.1, hmove b⟩).2 u hu
        refine ⟨hP, ?_, fun i hi => by cases hi⟩
        have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
        have hr : (radius z (S none).1 a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hrad none).ne'
        have h0 : f a (Γ ⟨b.1, hmove b⟩ u) - c₀ ≠ 0 := fun h => hu0 b u hu (by
          rw [← hval]
          simp [endCoord, coord, show f a (Γ ⟨b.1, hmove b⟩ u) - center z (S none).1 a = 0 from h])
        simp only [endValue, R, ← hval, endCoord, coord, c₀, Complex.ofReal_div,
          Complex.ofReal_one]
        field_simp
    | some i =>
      obtain ⟨Γ, h1, h2, h3, h4, h5, -⟩ := hf.exists_leaf_pieces hz hm hδ hsa (S _).2.1 (S _).2.2
        hb (B.deg_mem _) (fun b => (B.chart_mem _ b).2) (B.chart_disjoint _) (B.sum_deg _) (U i)
        (by simp [hU1 i])
      have hmove : ∀ b : {b // B.label (S (some i)) b = T (some i)},
          B.label (S (some i)) b.1 = some (U i) := fun b => b.2.trans (hU i)
      refine ⟨fun b => Γ ⟨b.1, hmove b⟩, fun b => h2 _, fun b => h3 _, fun b b' hne =>
        h4 fun h => hne (Subtype.ext (congrArg Subtype.val h :)), ?_, fun b u hu => ?_⟩
      · have h5' : ⋃ b, Γ b '' ball 0 1 = V (some i) := by rw [h5, hU1 i]; rfl
        refine Subset.antisymm (iUnion_subset fun b => ?_) fun y hy => ?_
        · exact (subset_iUnion (fun b => Γ b '' ball 0 1) _).trans h5'.subset
        · obtain ⟨⟨b, hb'⟩, hy'⟩ := mem_iUnion.1 (h5'.symm.subset hy)
          exact mem_iUnion.2 ⟨⟨b, hb'.trans (hU i).symm⟩, hy'⟩
      · have hub : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hu.2
        have hval := h1 ⟨b.1, hmove b⟩ u hub
        have hP : Γ ⟨b.1, hmove b⟩ u ∉ P a :=
          (h5.subset (mem_iUnion.2 ⟨_, mem_image_of_mem _ hub⟩)).1
        simp only [endCoord, childCenter, coord_sub, hU1 i, center_singleton] at hval
        have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
        have hr : (radius z (S (some i)).1 a : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (hrad _).ne'
        refine ⟨hP, ?_, fun j hj h => hu0 b u hu ?_⟩
        · simp only [endValue, p, ρ, ← hval, Complex.ofReal_mul]
          field_simp
          ring
        · obtain rfl : i = j := Option.some_injective _ hj
          rw [← hval, h, sub_self, zero_div, zero_div]
  choose Γ hΓd hΓi hΓdisj hΓV hΓval using hpieces
  -- the parts are disjoint
  have hzone : ∀ i w, w ∈ neck z δ (S (some i)).1 {i} a → w ∈ zone z δ (S none).1 a :=
    fun i w hw => hnone.1 ▸
      (hsa.owner _ (S _).2.1 (S _).2.2 w (Or.inr ⟨_, hchild i, hw⟩)).1
  have huniq : ∀ i j w, w ∈ neck z δ (S (some i)).1 {i} a → w ∈ neck z δ (S (some j)).1 {j} a →
      i = j := fun i j w hw hw' => by
    obtain ⟨-, huS, hch⟩ :=
      hsa.owner _ (S (some i)).2.1 (S (some i)).2.2 w (Or.inr ⟨_, hchild i, hw⟩)
    have h := huS _ (S (some j)).2.1 (S (some j)).2.2 (Or.inr ⟨_, hchild j, hw'⟩)
    have hj : ({j} : Finset (Fin m)) = {i} :=
      (hch {i} (hchild i) hw.1).2 {j} (h ▸ hchild j) (h ▸ hw'.1)
    exact (Finset.singleton_injective hj).symm
  have hV : Pairwise (Disjoint on V) := by
    rintro (_ | i) (_ | j) hne <;> refine Set.disjoint_left.2 fun y hy hy' => ?_
    · exact hne rfl
    · exact hy.elim hy'.1 fun h => h (hzone j _ hy'.2)
    · exact hy'.elim hy.1 fun h => h (hzone i _ hy.2)
    · exact hne (congrArg some (huniq i j _ hy.2 hy'.2))
  have hsubV : ∀ e (b : {b // B.label (S e) b = T e}), Γ e b '' ball 0 1 ⊆ V e := fun e b =>
    (subset_iUnion (fun b => Γ e b '' ball 0 1) b).trans (hΓV e).subset
  -- every pole and every point over one of the moving points is a centre
  have hreg : ∀ x, x ∉ range (fun s : Σ e, {b // B.label (S e) b = T e} => Γ s.1 s.2 0) →
      x ∉ P a ∧ f a x ∉ range fun i => z i a := by
    intro x hx
    have key : ∀ e, x ∈ V e → ∀ (h : ∀ b, ∀ u ∈ ring 0 1, Γ e b u ≠ x), False := fun e he h => by
      obtain ⟨b, u, hu, hux⟩ := mem_iUnion.1 ((hΓV e).symm.subset he)
      rcases eq_or_ne u 0 with rfl | hu0
      · exact hx ⟨⟨e, b⟩, hux⟩
      · exact h b u ⟨norm_pos_iff.2 hu0, mem_ball_zero_iff.1 hu⟩ hux
    have hxP : x ∉ P a := fun hP => key none (Or.inl hP) fun b u hu he =>
      (hΓval none b u hu).1 (he ▸ hP)
    refine ⟨hxP, ?_⟩
    rintro ⟨i, hi : z i a = f a x⟩
    refine key (some i) ⟨hxP, hi ▸ ⟨?_, fun h => by simp at h⟩⟩ fun b u hu he =>
      (hΓval (some i) b u hu).2.2 i rfl (he ▸ hi.symm)
    obtain ⟨-, hss, hci⟩ :=
      isCluster_of_mem_children hz (S (some i)).2.1 (S (some i)).2.2 (hchild i)
    rw [← hci i (Finset.mem_singleton_self i)]
    exact (hsa.points _ (S (some i)).2.1 (S (some i)).2.2 i).2
      (hss.subset (Finset.mem_singleton_self i))
  have htrans : ∀ w, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun v : ℂ => v - c₀) w := fun w =>
    isLocalDiffeomorphAt_of_deriv_ne_zero
      (Eventually.of_forall fun v => contDiffAt_id.sub contDiffAt_const) (by simp)
  have hsum : ∀ e, ∑ s : (Σ e, {b // B.label (S e) b = T e}) with s.1 = e,
      B.deg (S s.1) s.2.1 = d := fun e => by
    refine Eq.trans ?_ (B.sum_deg (S e) (T e))
    rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single e
      (fun e' _ hne => Finset.sum_eq_zero fun b _ => if_neg hne) (by simp),
      Finset.sum_subtype (p := fun b => B.label (S e) b = T e)
        (Finset.univ.filter fun b => B.label (S e) b = T e) (by simp)]
    · simp only [if_true]
    · infer_instance
  have h := genus_count_of_discs (D a) (hf.nodes_eq a) p hρ hR
    (f := fun x => f a x - c₀) (o := fun s : Σ e, {b // B.label (S e) b = T e} => s.1)
    (k := fun s => B.deg (S s.1) s.2.1) (fun s => (B.deg_mem _ _).1)
    (B := fun s => Γ s.1 s.2) (fun s => hΓd _ _) (fun s => hΓi _ _)
    (by
      rintro ⟨e, b⟩ ⟨e', b'⟩ hne
      by_cases he : e = e'
      · subst he
        exact hΓdisj e fun h => hne (congrArg (Sigma.mk e) h)
      · exact (hV he).mono (hsubV e b) (hsubV e' b'))
    (fun x hx => IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ
      (hf.regular a x (hreg x hx).1 (hreg x hx).2) (htrans _))
    (fun s u hu => (hΓval s.1 s.2 u hu).2.1) hsum
  rw [h, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- **The genera of the bodies of a cluster tree**, with one node for each lower end, add up to
the genus. -/
theorem IsBranchedFamily.genus_count_of_clusterBodies (hf : IsBranchedFamily D f P z d)
    (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hm : 1 < m) (hδ : 0 < δ)
    (hδ' : δ < 1 / 4)
    (hsep : ∀ (S : Finset (Fin m)) (i j : Fin m),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖)
    (B : ClusterBodies D f P z d l δ)
    (π : {s // B.IsLowerEnd s} ≃ {s // B.IsUpperEnd s}) :
    (∑ᶠ K : ConnectedComponents (Σ S, B.carrier S),
      Surface.genus {x // ConnectedComponents.mk x = K}) + Nat.card {s // B.IsLowerEnd s} + 1 =
        g + Nat.card (ConnectedComponents (Σ S, B.carrier S)) := by
  classical
  obtain ⟨S, T, hnone, hsome, hends⟩ := B.exists_caps hz hm
  have := fun S : Body l z => finite_connectedComponents (B.carrier S)
  have hchildren : ∑ S : Body l z, (children l z S.1).card + 1 =
      Fintype.card (Body l z) + m := by
    have h := sum_card_children_add_one hz hm
      (B := Finset.univ.filter fun S => IsCluster l z S ∧ 1 < S.card) (fun S => by simp)
    rw [Finset.sum_subtype (p := fun S => IsCluster l z S ∧ 1 < S.card) _ (by simp),
      ← Fintype.card_subtype] at h
    exact h
  refine genus_count_of_bodies (i := fun S x => (⟨S, x⟩ : Σ S, B.carrier S))
    (fun S => IsOpenEmbedding.sigmaMk) bijective_id (g := g) (d := d)
    (c := fun S => (children l z S.1).card) (M := B.size)
    (fun S => ?_) hchildren ?_ (hf.genus_count_of_caps hz hm hδ hδ' hsep B hnone hsome)
  · have := finsum_genus_of_ends (childPoint l z S.1) (ρ := fun _ => δ) (fun _ => hδ)
      (R := 1 / δ) (one_div_pos.2 hδ) (fun b => (B.deg_mem S b).1) (B.chart_mem S)
      (B.chart_disjoint S) (B.fn_regular S) (B.fn_chart S) (B.sum_deg S)
    rw [this, Fintype.card_coe]
  · rw [Nat.card_congr π.symm] at hends
    rw [two_mul, ← hends, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp

end StableMappingClass.Moduli
