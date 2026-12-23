/-
The functionals of the bands along the straight and along the wound arc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistBandSide
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistReduce

/-!
# The bands of the twist

On a decomposition of an annulus by its circles, a straight and a wound arc, all subdivided, the
functionals of the bands of one shape along the two arcs differ on fixed string nets by the twist
of the colour of a disc.

## Main results

* `IsBandIn.bandNet_eq_mul_of_twistPaths`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TuraevViro.Excision (CellRelabel leftDualColours base_eq_of_leftDualColours_ne_none)

section Cells

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The two cells along a path through vertices of valency two. -/
theorem face_path_ends {x y : D} {n : ℕ} (hn : (⇑(M.flip * M.rot))^[n] (M.flip x) = y)
    (hm : ∀ m < n, M.rot (M.rot ((⇑(M.flip * M.rot))^[m] (M.flip x))) =
      (⇑(M.flip * M.rot))^[m] (M.flip x)) :
    M.face y = M.face (M.flip x) ∧ M.face (M.flip y) = M.face x := by
  induction n generalizing y with
  | zero =>
    obtain rfl := hn
    exact ⟨rfl, by rw [Function.iterate_zero_apply, M.flip_flip]⟩
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih rfl fun m hlt => hm m (Nat.lt_succ_of_lt hlt)
    set z := (⇑(M.flip * M.rot))^[n] (M.flip x) with hz
    have hy : y = M.flip (M.rot z) := by
      rw [← hn, Function.iterate_succ_apply', Equiv.Perm.mul_apply]
    subst hy
    have key : ∀ u, M.face (M.flip (M.rot u)) = M.face u := fun u => by
      have h := face_next M (M.flip (M.rot u))
      rwa [Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
        eq_comm] at h
    refine ⟨(key z).trans h₁, ?_⟩
    rw [M.flip_flip, ← key (M.rot z), hm n (Nat.lt_succ_self n)]
    exact h₂

variable {D₁ V₁ E₁ F₁ Dp Vp Ep Fp : Type t} [Finite D₁] [Finite Dp]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {P : CombinatorialMapB Dp Vp Ep Fp} {κ : Dp → D}
  {ι : D₁ → Dp} {d : Dp}

/-- Darts of one cell below come from one cell or from those beside the edge. -/
theorem colour_eq_of_face_eq {α : Type*} {Y : F → Option α} (he : P.IsEdgeErasure M₁ ι d)
    (hP : ∀ x y, P.face x = P.face y ↔ M.face (κ x) = M.face (κ y))
    (h₁ : Y (M.face (κ d)) = none) (h₂ : Y (M.face (κ (P.flip d))) = none) {a b : D₁}
    (hab : M₁.face a = M₁.face b) :
    M.face (κ (ι a)) = M.face (κ (ι b)) ∨
      Y (M.face (κ (ι a))) = none ∧ Y (M.face (κ (ι b))) = none := by
  have key : ∀ x, P.face x = P.face d ∨ P.face x = P.face (P.flip d) → Y (M.face (κ x)) = none := by
    rintro x (e | e) <;> rw [(hP _ _).1 e]
    exacts [h₁, h₂]
  rw [← he.faceMap_face, ← he.faceMap_face] at hab
  rcases (he.faceMap_eq_iff _ _).1 hab with e | ⟨ea, eb⟩
  · exact Or.inl ((hP _ _).1 e)
  · exact Or.inr ⟨key _ ea, key _ eb⟩

end Cells

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o p : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {Rm : Type t} [Finite Rm] {ρ : Type*} [Fintype ρ] {S : BandShape C Rm ρ}
  {Γ₀ Γ₁ : Set E} {j : Rm → D} {disc : ρ → F} {g : D → D} {lq ll lc : List D}
  {c₁ l q c₁' c₀ l' q' c₀' : D}

/-- **The bands along the two arcs differ by the twist.** -/
theorem IsBandIn.bandNet_eq_mul_of_twistPaths
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hr : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)
    (hp : IsTwistPaths M c₁ l q c₁' c₀ l' q' c₀')
    (hv : ∀ v ∈ lq ++ ll ++ lc, M.rot (M.rot v) = v ∧ M.rot v ≠ v ∧ p.1 (M.rot v) = !p.1 v)
    (hnd : ((lq ++ ll ++ lc).map M.vert).Nodup)
    (hord : ∀ L, L = lq ∨ L = ll ∨ L = lc → ∀ (a : List D) (v : D) (b : List D), L = a ++ v :: b →
      (∀ u ∈ L, M.flip v ≠ u ∧ M.flip v ≠ M.rot u) ∨ ∃ u ∈ a, M.flip v = M.rot u)
    (hmem : ∀ x, x ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] ↔
      ∀ v ∈ lq ++ ll ++ lc, x ≠ v ∧ x ≠ M.rot v)
    (hll : ∀ v ∈ ll, ∀ x ∈ [v, M.flip v, M.flip (M.rot v)], ∀ u ∈ lq, x ≠ u ∧ x ≠ M.rot u)
    (hlc : ∀ v ∈ lc, ∀ x ∈ [v, M.flip v, M.flip (M.rot v)],
      ∀ u ∈ lq ++ ll, x ≠ u ∧ x ≠ M.rot u)
    (hqp : ∃ n, (⇑(M.flip * M.rot))^[n] (M.flip q) = q' ∧ ∀ m < n, ∃ u ∈ lq,
      (⇑(M.flip * M.rot))^[m] (M.flip q) = u ∨ (⇑(M.flip * M.rot))^[m] (M.flip q) = M.rot u)
    (hlp : ∃ n, (⇑(M.flip * M.rot))^[n] (M.flip l) = l' ∧ ∀ m < n, ∃ u ∈ ll,
      (⇑(M.flip * M.rot))^[m] (M.flip l) = u ∨ (⇑(M.flip * M.rot))^[m] (M.flip l) = M.rot u)
    (hq : M.face q' ≠ M.face q) (hl : M.face l ≠ M.face l')
    (hbase : ∀ f, base.1 f ∈ [c₁, l, q, c₁', c₀, l', q', c₀'])
    (hΓ₀ : ∀ x, M.edge x ∈ Γ₀ ↔ (∀ u ∈ lq, x ≠ u ∧ x ≠ M.rot u) ∧ x ≠ q ∧ x ≠ q')
    (hΓ₁ : ∀ x, M.edge x ∈ Γ₁ ↔ (∀ u ∈ ll, x ≠ u ∧ x ≠ M.rot u) ∧ x ≠ l ∧ x ≠ l')
    (hg : IsSpineMap M {f | Y f = none} Γ₀ M {f | Y f = none} Γ₁ g)
    (hgl : g l = q) (hgll : ll.map g = lq) (hglc : lc.map g = lc)
    (hpg : ∀ x, M.edge x ∈ Γ₀ → p.1 (g x) = p.1 x)
    (h₀ : IsBandIn S M o base Y Γ₀ j disc) (hs₀ : h₀.cutRim.IsCutSphere k C o base)
    (h₁ : IsBandIn S M o base Y Γ₁ (g ∘ j) disc) (hs₁ : h₁.cutRim.IsCutSphere k C o base)
    {b₀ : Rm} (hb₀ : M.vert (g (j b₀)) ≠ M.vert (M.flip (g (j b₀))))
    {t : k} (ht : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app
        (treeColour (leftDualColours Y (M.face c₀')) ⊗ 𝟙_ (DrinfeldCenter C)) = t • 𝟙 _)
    (gr : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
    (w : k) {z : extendedSpace k C M o base.1 (leftDualColours Y)}
    (hz : z ∈ fixedNets k M o base.1 (leftDualColours Y)) :
    h₁.bandNet hs₁ gr θ r w z = t * h₀.bandNet hs₀ gr θ r w z := by
  classical
  -- the darts at the two marked points
  have hne : ∀ x, x ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] → ∀ v ∈ lq ++ ll ++ lc,
      x ≠ v ∧ x ≠ M.rot v := fun x hx => (hmem x).1 hx
  have hsub : ∀ L, L = lq ∨ L = ll ∨ L = lc → L.Sublist (lq ++ ll ++ lc) := by
    rintro L (rfl | rfl | rfl)
    exacts [(List.sublist_append_left ..).trans (List.sublist_append_left ..),
      (List.sublist_append_right ..).trans (List.sublist_append_left ..),
      List.sublist_append_right ..]
  have hvert : ∀ x y, x ∈ [c₁, l, q, c₁'] → y ∈ [c₀, l', q', c₀'] → M.vert x ≠ M.vert y := by
    intro x y hx hy e
    obtain ⟨h1, h2, h3, h4⟩ := hp.rot_first
    have hstep : ∀ z ∈ {z | z ∈ [c₁, l, q, c₁']}, M.rot z ∈ {z | z ∈ [c₁, l, q, c₁']} := by
      intro z hz
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      exacts [Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inl h2)), Or.inr (Or.inr (Or.inr h3)),
        Or.inl h4]
    have hy' : y ∈ [c₁, l, q, c₁'] := mem_of_sameCycle hstep ((M.vert_eq_iff x y).1 e) hx
    have hd := List.nodup_append.1
      (show ([c₁, l, q, c₁'] ++ [c₀, l', q', c₀']).Nodup from hp.nodup)
    exact hd.2.2 y hy' y hy rfl
  -- the darts fixed by the spine map
  have hgdisc : ∀ x, Y (M.face x) ≠ none → g x = x := fun x hx => by
    obtain ⟨i, hi⟩ := h₀.exists_disc _ hx
    have hmap : (walk M (base.1 (disc i))).map g = (walk M (base.1 (disc i))).map id := by
      conv_lhs => rw [← h₀.side_eq i]
      rw [List.map_id, ← h₁.side_eq i, List.map_map]
      exact List.map_congr_left fun b _ => hg.flip_eq _ (h₀.cutRim.edge_rim b)
    exact List.map_inj_left.1 hmap x ((mem_walk_iff M _ _).2 (hi.symm.trans (base.2 _).symm))
  have hgnone : ∀ x, M.edge x ∈ Γ₀ → (Y (M.face (g x)) = none ↔ Y (M.face x) = none) :=
    fun x hx => hg.face_mem_iff x hx
  have hgo : ∀ x, M.edge x ∈ Γ₀ → o.1 (g x) = o.1 x := fun x hx => by
    by_cases hY : Y (M.face x) = none
    · obtain ⟨b, rfl⟩ := h₀.cutRim.mem_range.2 ⟨hY, hx⟩
      have e₁ := h₁.sign_eq b
      rw [o.2, ← h₀.sign_eq b, o.2, Function.comp_apply] at e₁
      exact Bool.not_inj e₁
    · rw [hgdisc x hY]
  have hin : ∀ u ∈ ll ++ lc, M.edge u ∈ Γ₀ ∧ M.edge (M.rot u) ∈ Γ₀ := fun u hu => by
    have hu' : u ∈ lq ++ ll ++ lc := by
      rw [List.append_assoc]
      exact List.mem_append_right _ hu
    have hdis : ∀ v ∈ lq, M.vert u ≠ M.vert v := fun v hv' e => by
      rw [List.append_assoc, List.map_append] at hnd
      exact (List.nodup_append.1 hnd).2.2 _ (List.mem_map_of_mem hv') _ (List.mem_map_of_mem hu)
        e.symm
    have hrot : ∀ z, M.vert (M.rot z) = M.vert z := fun z =>
      ((M.vert_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
    have hne' : ∀ x, (x = u ∨ x = M.rot u) → x ≠ q ∧ x ≠ q' := by
      rintro x hx
      constructor <;> intro e <;> subst e
      · exact hx.elim (hne _ (by simp) u hu').1 (hne _ (by simp) u hu').2
      · exact hx.elim (hne _ (by simp) u hu').1 (hne _ (by simp) u hu').2
    exact ⟨(hΓ₀ u).2 ⟨fun v hv' => ⟨fun e => hdis v hv' (by rw [e]),
        fun e => hdis v hv' (by rw [e, hrot])⟩, hne' u (Or.inl rfl)⟩,
      (hΓ₀ _).2 ⟨fun v hv' => ⟨fun e => hdis v hv' (by rw [← e, hrot]),
        fun e => hdis v hv' (by rw [← hrot u, e, hrot])⟩, hne' _ (Or.inr rfl)⟩⟩
  have hgrot : ∀ u ∈ ll ++ lc, g (M.rot u) = M.rot (g u) := fun u hu => by
    obtain ⟨hu₀, hu₁⟩ := hin u hu
    obtain ⟨n, hn, hm⟩ := hg.turn u 0 hu₀ hu₁ fun m hm => absurd hm (Nat.not_lt_zero m)
    rw [zero_add, Function.iterate_one] at hn
    rcases n with - | n
    · exact hn.symm
    · refine absurd ?_ (hm 0 n.succ_pos)
      rw [zero_add, Function.iterate_one]
      have hgu : g u ∈ lq ++ lc := by
        rw [← hgll, ← hglc, ← List.map_append]
        exact List.mem_map_of_mem hu
      have hgu' : g u ∈ lq ++ ll ++ lc := by
        simp only [List.mem_append] at hgu ⊢
        tauto
      have hrot : ∀ z, M.vert (M.rot z) = M.vert z := fun z =>
        ((M.vert_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
      have hdis : ∀ v ∈ ll, M.vert (g u) ≠ M.vert v := fun v hv' e => by
        simp only [List.map_append, List.nodup_append, List.mem_append] at hnd hgu
        rcases hgu with hq' | hc'
        · exact hnd.1.2.2 _ (List.mem_map_of_mem hq') _ (List.mem_map_of_mem hv') e
        · exact hnd.2.2 _ (Or.inr (List.mem_map_of_mem hv')) _ (List.mem_map_of_mem hc') e.symm
      refine (hΓ₁ _).2 ⟨fun v hv' => ⟨fun e => hdis v hv' (by rw [← e, hrot]),
        fun e => hdis v hv' (by rw [← hrot (g u), e, hrot])⟩, fun e => ?_, fun e => ?_⟩
      · exact (hne l (by simp) _ hgu').2 e.symm
      · exact (hne l' (by simp) _ hgu').2 e.symm
  have hgeight : ∀ x, M.edge x ∈ Γ₀ → x ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] →
      g x ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] := fun x hx hx8 => by
    refine (hmem _).2 fun v hv' => ?_
    have key : ∀ u ∈ ll ++ lc, g x ≠ g u ∧ g x ≠ M.rot (g u) := fun u hu => by
      have hu' : u ∈ lq ++ ll ++ lc := by
        rw [List.append_assoc]
        exact List.mem_append_right _ hu
      rw [← hgrot u hu]
      exact ⟨fun e => (hne x hx8 u hu').1 (hg.injOn _ _ hx (hin u hu).1 e),
        fun e => (hne x hx8 u hu').2 (hg.injOn _ _ hx (hin u hu).2 e)⟩
    simp only [List.mem_append] at hv'
    rcases hv' with (hv' | hv') | hv'
    · rw [← hgll] at hv'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv'
      exact key u (List.mem_append_left _ hu)
    · exact ((hΓ₁ _).1 (hg.edge_mem x hx)).1 v hv'
    · rw [← hglc] at hv'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv'
      exact key u (List.mem_append_right _ hu)
  -- the three chains and the two bands below
  have hbv : ∀ f, ∀ v ∈ lq ++ ll ++ lc, base.1 f ≠ v ∧ base.1 f ≠ M.rot v :=
    fun f => hne _ (hbase f)
  obtain ⟨Dp₀, Vp₀, Ep₀, Fp₀, _, P₀, p₀, cp₀, YP₀, κ₀, T₀, bB₀, hB₀, hBY₀, d₀, D₀, V₀, E₀, F₀, _,
    M₀, ι₀, o₀, b₀', Y₀, hc₀, hn₀, hZ₀, B₀, ⟨hd₀, hd₀'⟩, hbB₀, hnew₀, ⟨hY₀, hdb₀, -⟩,
    ⟨hrange₀, hflip₀, hrot₀, -⟩, oA₀, hoA₀, G₀, hG₀, j₀, hj₀, disc₀, hdisc₀, hb0, hsb0, hv₀⟩ :=
    h₀.exists_erasedPath hdim hs₀ (p := p) (L := lq)
      (fun v hv' => hv v ((hsub lq (Or.inl rfl)).subset hv'))
      (hnd.sublist ((hsub lq (Or.inl rfl)).map _)) (hord lq (Or.inl rfl))
      (fun f v hv' => hbv f v ((hsub lq (Or.inl rfl)).subset hv')) (e := q') (e' := q)
      (fun v hv' => hne q' (by simp) v ((hsub lq (Or.inl rfl)).subset hv'))
      (fun v hv' => hne q (by simp) v ((hsub lq (Or.inl rfl)).subset hv'))
      ⟨q, q', Or.inr ⟨rfl, rfl⟩, hqp⟩ (hvert q q' (by simp) (by simp)).symm hq
      fun x => (hΓ₀ x).trans (and_congr_right fun _ => and_comm)
  obtain ⟨Dp₁, Vp₁, Ep₁, Fp₁, _, P₁, p₁, cp₁, YP₁, κ₁, T₁, bB₁, hB₁, hBY₁, d₁, D₁, V₁, E₁, F₁, _,
    M₁, ι₁, o₁, b₁', Y₁, hc₁, hn₁, hZ₁, B₁, ⟨hd₁, hd₁'⟩, hbB₁, -, ⟨hY₁, hdb₁, hface₁⟩,
    ⟨hrange₁, hflip₁, hrot₁, hvert₁⟩, oA₁, hoA₁, G₁, hG₁, j₁, hj₁, disc₁, hdisc₁, hb1, hsb1,
      hv₁⟩ :=
    h₁.exists_erasedPath hdim hs₁ (p := p) (L := ll)
      (fun v hv' => hv v ((hsub ll (Or.inr (Or.inl rfl))).subset hv'))
      (hnd.sublist ((hsub ll (Or.inr (Or.inl rfl))).map _)) (hord ll (Or.inr (Or.inl rfl)))
      (fun f v hv' => hbv f v ((hsub ll (Or.inr (Or.inl rfl))).subset hv')) (e := l) (e' := l')
      (fun v hv' => hne l (by simp) v ((hsub ll (Or.inr (Or.inl rfl))).subset hv'))
      (fun v hv' => hne l' (by simp) v ((hsub ll (Or.inr (Or.inl rfl))).subset hv'))
      ⟨l, l', Or.inl ⟨rfl, rfl⟩, hlp⟩ (hvert l l' (by simp) (by simp)) hl hΓ₁
  obtain ⟨Dc, Vc, Ec, Fc, _, Mc, oc, ccf, Zc, κc, Tc, Bc⟩ := exists_vertexChain k M p base.1
    base.2 (leftDualColours Y) lc
    (fun v hv' => hv v ((hsub lc (Or.inr (Or.inr rfl))).subset hv'))
    (hnd.sublist ((hsub lc (Or.inr (Or.inr rfl))).map _))
    (fun f v hv' => hbv f v ((hsub lc (Or.inr (Or.inr rfl))).subset hv'))
    (hord lc (Or.inr (Or.inr rfl)))
  -- the isomorphism below
  have hu₀ : Function.Injective (κ₀ ∘ ι₀) := (B₀.injective k).comp hc₀.1.injective
  have hu₁ : Function.Injective (κ₁ ∘ ι₁) := (B₁.injective k).comp hc₁.1.injective
  obtain ⟨R, hR⟩ := hg.exists_cellRelabel hu₀ hrange₀ hflip₀ hrot₀ hu₁ hrange₁ hflip₁ hrot₁
  simp only [Function.comp_apply] at hR
  let b₁'' : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f} :=
    ⟨fun f => R.dart (b₀'.1 (R.face.symm f)), fun f => by
      rw [← R.map_face, b₀'.2, Equiv.apply_symm_apply]⟩
  have hb : ∀ f, R.dart (b₀'.1 f) = b₁''.1 (R.face f) := fun f => by
    show _ = R.dart (b₀'.1 (R.face.symm (R.face f)))
    rw [Equiv.symm_apply_apply]
  have hgΓ : ∀ x, M.edge (κ₀ (ι₀ x)) ∈ Γ₀ := fun x => (hrange₀ _).1 ⟨x, rfl⟩
  have hnl : Y (M.face l) = none := h₁.cutRim.face_mem _ fun hx => ((hΓ₁ l).1 hx).2.1 rfl
  have hnl' : Y (M.face l') = none := h₁.cutRim.face_mem _ fun hx => ((hΓ₁ l').1 hx).2.2 rfl
  have hsame₁ : ∀ a b, M₁.face a = M₁.face b → M.face (κ₁ (ι₁ a)) = M.face (κ₁ (ι₁ b)) ∨
      Y (M.face (κ₁ (ι₁ a))) = none ∧ Y (M.face (κ₁ (ι₁ b))) = none := fun a b =>
    colour_eq_of_face_eq hc₁.1 (B₁.face_eq_iff k) (by rw [hd₁]; exact hnl)
      (by rw [hd₁']; exact hnl')
  have hYR : ∀ f, Y₀ f = Y₁ (R.face f) := fun f => by
    have e : M₁.face (R.dart (b₀'.1 f)) = M₁.face (b₁'.1 (R.face f)) := by
      rw [← R.map_face, b₀'.2, b₁'.2]
    have e₁ : Y (M.face (g (κ₀ (ι₀ (b₀'.1 f))))) = Y₁ (R.face f) := by
      rw [← hR, hY₁]
      rcases hsame₁ _ _ e with e₂ | ⟨e₂, e₃⟩
      · rw [e₂]
      · rw [e₂, e₃]
    rw [hY₀, ← e₁]
    by_cases hY : Y (M.face (κ₀ (ι₀ (b₀'.1 f)))) = none
    · rw [hY, (hgnone _ (hgΓ _)).2 hY]
    · rw [hgdisc _ hY]
  have hZR : ∀ f, leftDualColours Y₀ f = leftDualColours Y₁ (R.face f) := fun f =>
    congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
      fun Z => (ᘁZ : DrinfeldCenter C)) (hYR f)
  have hpR : ∀ x, o₀.1 x = o₁.1 (R.dart x) := fun x => by
    rw [hc₀.2.1, hc₁.2.1, B₀.orientation_eq k, B₁.orientation_eq k, hR]
    exact (hpg _ (hgΓ x)).symm
  have hoR : ∀ x, oA₀.1 x = oA₁.1 (R.dart x) := fun x => by
    rw [hoA₀, hoA₁, hR]
    exact (hgo _ (hgΓ x)).symm
  have hb₁Y : ∀ f, Y₁ f ≠ none → b₁'.1 f = b₁''.1 f := fun f hf => by
    refine hu₁ ?_
    show κ₁ (ι₁ (b₁'.1 f)) = κ₁ (ι₁ (R.dart (b₀'.1 (R.face.symm f))))
    have hY₀' : Y₀ (R.face.symm f) ≠ none := by
      rw [hYR, Equiv.apply_symm_apply]
      exact hf
    rw [hdb₁ f hf, hR, hgdisc _ (by rw [← hY₀]; exact hY₀'), hdb₀ _ hY₀']
    have e : M₁.face (b₁'.1 f) = M₁.face (b₁''.1 f) := (b₁'.2 f).trans (b₁''.2 f).symm
    rcases hsame₁ _ _ e with e₂ | ⟨e₂, -⟩
    · rw [e₂]
      show base.1 (M.face (κ₁ (ι₁ (R.dart (b₀'.1 (R.face.symm f)))))) = _
      rw [hR, hgdisc _ (by rw [← hY₀]; exact hY₀')]
    · exact absurd e₂ (by rw [← hY₁]; exact hf)
  have hb₁f : ∀ f, M₁.face (b₁'.1 f) = M₁.face (b₁''.1 f) := fun f =>
    (b₁'.2 f).trans (b₁''.2 f).symm
  have hstep : κ₀ ((P₀.rot⁻¹ * P₀.flip) d₀) = l := by
    refine M.rot.injective ?_
    rw [← B₀.rot_apply k, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, hd₀',
      hp.rot_first.2.1]
  have hS : ∀ x, x ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] ↔
      x ∈ Set.range κ₀ ∧ x ∈ Set.range κ₁ ∧ x ∈ Set.range κc := fun x => by
    rw [hmem, B₀.mem_range_iff k, B₁.mem_range_iff k, Bc.mem_range_iff k]
    simp only [List.forall_mem_append, and_assoc]
  have hll' : ∀ v ∈ ll, v ∈ Set.range κ₀ ∧ M.flip v ∈ Set.range κ₀ ∧
      M.flip (M.rot v) ∈ Set.range κ₀ := fun v hv' =>
    ⟨(B₀.mem_range_iff k _).2 (hll v hv' _ (by simp)),
      (B₀.mem_range_iff k _).2 (hll v hv' _ (by simp)),
      (B₀.mem_range_iff k _).2 (hll v hv' _ (by simp))⟩
  have hlc' : ∀ v ∈ lc, ∀ x ∈ [v, M.flip v, M.flip (M.rot v)],
      x ∈ Set.range κ₀ ∧ x ∈ Set.range κ₁ := fun v hv' x hx =>
    ⟨(B₀.mem_range_iff k x).2 fun u hu => hlc v hv' x hx u (List.mem_append_left _ hu),
      (B₁.mem_range_iff k x).2 fun u hu => hlc v hv' x hx u (List.mem_append_right _ hu)⟩
  have hk₀ : ∀ f, κ₀ (bB₀ f) ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] := fun f => by
    rcases hbB₀ f with e | e | ⟨f', e⟩ <;> rw [e]
    exacts [by simp, by simp, hbase f']
  have hk₁ : ∀ f, κ₁ (bB₁ f) ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] := fun f => by
    rcases hbB₁ f with e | e | ⟨f', e⟩ <;> rw [e]
    exacts [by simp, by simp, hbase f']
  have hk₁' : ∀ f, κ₁ (ι₁ (b₁''.1 f)) ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] := fun f => by
    show κ₁ (ι₁ (R.dart _)) ∈ _
    rw [hR]
    refine hgeight _ (hgΓ _) ?_
    rcases hc₀.2.2.2.2.2 (R.face.symm f) with e | e
    · rw [e, hstep]
      simp
    · rw [← e]
      exact hk₀ _
  have hnewR : R.face (hc₀.1.faceMap (P₀.face d₀)) = hc₁.1.faceMap (P₁.face d₁) := by
    rw [← b₀'.2 (hc₀.1.faceMap (P₀.face d₀)), R.map_face, ← hc₁.1.faceMap_face,
      ← hc₁.faceMap_face_flip]
    refine congrArg hc₁.1.faceMap ((B₁.face_eq_iff k _ _).2 ?_)
    rw [hR, hnew₀, hstep, hgl, hd₁']
    obtain ⟨n, hn, hm⟩ := hqp
    have hpath := (face_path_ends hn fun m hlt => by
      obtain ⟨u, hu, e⟩ := hm m hlt
      obtain ⟨hrr, -, -⟩ := hv u ((hsub lq (Or.inl rfl)).subset hu)
      rcases e with e | e <;> rw [e, hrr]).2
    have hnext : ∀ u, M.face (M.flip (M.rot u)) = M.face u := fun u => by
      have h := face_next M (M.flip (M.rot u))
      rwa [Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
        eq_comm] at h
    rw [← hpath, ← hnext l', hp.rot_second.2.1]
  have hQ : κ₁ (ι₁ (b₁''.1 (hc₁.1.faceMap (P₁.face d₁)))) = q := by
    rw [← hnewR, ← hb, hR, hnew₀, hstep, hgl]
  have hlist : ∀ zs : List D₀, zs.map (fun z => κ₀ (ι₀ z)) = ll ++ lc →
      zs.map (fun z => κ₁ (ι₁ (R.dart z))) = lq ++ lc := fun zs hzs => by
    rw [← hgll]
    conv_rhs => rw [← hglc, ← List.map_append, ← hzs, List.map_map]
    exact List.map_congr_left fun z _ => hR z
  have hRl : ∀ x, κ₀ (ι₀ x) = l → κ₁ (ι₁ (R.dart x)) = q := fun x hx => by rw [hR, hx, hgl]
  -- the two nets
  have hreo : ∀ {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
      (a a' : Orientation M') (b : F' → D') (W : F' → Option (Center C))
      (x : extendedSpace k C M' a b W), x ∈ fixedNets k M' a b W →
      extendedReorient k M' a a' b W x ∈ fixedNets k M' a' b W :=
    fun a a' b W x hx => (map_fixedNets_of_equiv k (extendedReorient k _ a a' b W) (Equiv.refl _)
      fun pt X => extendedReorient_comp_extendedLoops k a a' b W (loopAt pt X)).le ⟨x, hx, rfl⟩
  have hcastW : ∀ {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
      (a : Orientation M') (b : F' → D') (W W' : F' → Option (Center C)) (e : ∀ f, W' f = W f)
      (x : extendedSpace k C M' a b W), x ∈ fixedNets k M' a b W →
      extendedPrecomp (fun f => eqToHom (congrArg discSource (e f))) x ∈
        fixedNets k M' a b W' := by
    intro D' V' E' F' _ M' a b W W' e x hx
    obtain rfl : W' = W := funext e
    rwa [show extendedPrecomp (fun f => eqToHom (congrArg discSource (e f))) x = x from
      LinearMap.congr_fun extendedPrecomp_id x]
  have hzp := hreo o p base.1 _ z hz
  let y₀ := extendedEraseEdgeNet k hc₀ hn₀ (extendedPrecomp
    (fun f => eqToHom (congrArg discSource (hZ₀ f))) (extendedRebase k p₀ hB₀ hBY₀
      (T₀ (extendedReorient k M o p base.1 (leftDualColours Y) z))))
  let y₁ := extendedEraseEdgeNet k hc₁ hn₁ (extendedPrecomp
    (fun f => eqToHom (congrArg discSource (hZ₁ f))) (extendedRebase k p₁ hB₁ hBY₁
      (T₁ (extendedReorient k M o p base.1 (leftDualColours Y) z))))
  have hy₀ : y₀ ∈ fixedNets k M₀ o₀ b₀'.1 (leftDualColours Y₀) :=
    extendedEraseEdgeNet_mem_fixedNets k hc₀ hn₀ (hcastW _ _ _ _ hZ₀ _
      (extendedRebase_mem_fixedNets k hB₀ hBY₀ ((B₀.injOn_fixedNets k hdim).1 hzp)))
  have hy₁ : y₁ ∈ fixedNets k M₁ o₁ b₁'.1 (leftDualColours Y₁) :=
    extendedEraseEdgeNet_mem_fixedNets k hc₁ hn₁ (hcastW _ _ _ _ hZ₁ _
      (extendedRebase_mem_fixedNets k hB₁ hBY₁ ((B₁.injOn_fixedNets k hdim).1 hzp)))
  have hbY := base_eq_of_leftDualColours_ne_none (base := b₁') (base' := b₁'') Y₁ hb₁Y
  have hcore := eq_smul_relabelNet_of_chains hdim hθ base.2 hp B₀ B₁ Bc hS hll' hlc' hB₀ hBY₀
    hc₀ hn₀ hZ₀ hd₀ hd₀' hk₀ hB₁ hBY₁ hc₁ hn₁ hZ₁ hd₁ hd₁' hk₁ hb₁f hbY hk₁' hQ R hZR hpR hb
    hlist hRl ht ⟨_, hzp⟩ y₀ (extendedRebase k o₁ hb₁f hbY y₁) rfl rfl
    (relabelNet_mem_fixedNets r R hYR hpR hb hZR hr hdim hy₀)
    (extendedRebase_mem_fixedNets k hb₁f hbY hy₁)
  -- the functionals
  have hb1' := hb1.rebase hb₁Y
  have hsb1' : hb1'.cutRim.IsCutSphere k C oA₁ b₁'' := hb1.cutRim.isCutSphere_rebase hsb1
  have hjR : ∀ b, R.dart (j₀ b) = j₁ b := fun b => hu₁ (by
    show κ₁ (ι₁ (R.dart (j₀ b))) = κ₁ (ι₁ (j₁ b))
    rw [hR, hj₀, hj₁]
    rfl)
  have hdiscR : ∀ i, R.face (disc₀ i) = disc₁ i := fun i => by
    have hY₀i : Y₀ (disc₀ i) ≠ none := by
      rw [hb0.colour_eq i]
      exact Option.some_ne_none _
    rw [← b₀'.2 (disc₀ i), R.map_face, ← b₁'.2 (disc₁ i)]
    refine hface₁ _ _ ?_
    rw [hR, hgdisc _ (by rw [← hY₀]; exact hY₀i), hdisc₀, hdisc₁]
  have hlen : lq.length = ll.length := by rw [← hgll, List.length_map]
  have hvert' : M₁.vert (j₁ b₀) ≠ M₁.vert (M₁.flip (j₁ b₀)) := fun e => hb₀ (by
    have := (hvert₁ _ _).1 e
    rwa [hflip₁, hj₁] at this)
  rw [hv₀ gr θ r w z, hv₁ gr θ r w z, hlen, mul_left_comm]
  refine congrArg (_ * ·) ?_
  rw [← hb1.bandNet_rebase r hb₁Y hb1' hsb1 hsb1' gr θ w]
  have hcomm : extendedRebase k oA₁ hb₁f hbY
      (extendedReorient k M₁ o₁ oA₁ b₁'.1 (leftDualColours Y₁) y₁) =
      t • relabelNet R hZR hoR hb k
        (extendedReorient k M₀ o₀ oA₀ b₀'.1 (leftDualColours Y₀) y₀) :=
    (extendedReorient_extendedRebase hb₁f hbY y₁).symm.trans (by
      rw [hcore, map_smul, relabelNet_extendedReorient R hZR hpR hoR hb])
  refine (congrArg (hb1'.bandNet hsb1' gr θ r w) hcomm).trans ?_
  rw [map_smul, smul_eq_mul]
  exact congrArg (t * ·) (hb0.bandNet_relabelNet r R hYR hoR hb hZR hr
    (fun e => iff_of_true (hG₀ e) (hG₁ _)) hjR hb1' hdiscR hsb0 hsb1' hvert' gr θ w _)

end ShortProofs.TuraevViroExtended
