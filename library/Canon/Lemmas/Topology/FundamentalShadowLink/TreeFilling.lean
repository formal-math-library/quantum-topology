/-
The blocks over a maximal subtree of the graph of a fundamental shadow link fill a ball.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Tubes
import Canon.Lemmas.Topology.FundamentalShadowLink.Tuck

/-!
# The blocks over a maximal subtree

The blocks over a subtree of the graph are laid out in a single block.  To attach a vertex at a free
corner, the block there is squeezed and the new block is tucked into the slab at the corner.

## Main results

* `FundamentalShadowLink.exists_treeFilling_eq`: the blocks over every maximal subtree fill a block.
* `FundamentalShadowLink.nonempty_treeFilling`
-/

noncomputable section

open Set

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The permutation of the coordinates, as a continuous map. -/
def permMap (σ : Equiv.Perm (Fin 4)) : C(Block, Block) where
  toFun := permBlock σ
  continuous_toFun := continuous_permBlock σ

theorem permBlock_inv_eq_iff {σ : Equiv.Perm (Fin 4)} {p q : Block} :
    permBlock σ⁻¹ q = p ↔ q = permBlock σ p := by
  constructor <;> rintro rfl <;> refine Subtype.ext (funext fun k => ?_)
  · exact congrArg q.1 (σ.apply_symm_apply k).symm
  · exact congrArg p.1 (σ.symm_apply_apply k)

/-- The blocks over a subtree with the vertices `S`, laid out in one block. -/
structure IsPartialFilling (S : Finset (Fin g)) (T : Set (Fin g × Fin 4)) (lam : Fin g → Bool)
    (h : Fin g → C(Block, Block)) : Prop where
  fst_mem : ∀ e ∈ T, e.1 ∈ S
  partner_mem : ∀ e ∈ T, D.partner e ∈ T
  ncard_tree : T.ncard + 2 = 2 * S.card
  connected : ∀ v ∈ S, ∀ w ∈ S,
    Relation.ReflTransGen (fun x y => ∃ i, (x, i) ∈ T ∧ (D.partner (x, i)).1 = y) v w
  layer_partner : ∀ e ∈ T, lam (D.partner e).1 = D.flipLayer e (lam e.1)
  exists_map_eq : ∀ q, ∃ v ∈ S, ∃ p, h v p = q
  map_eq_map_iff : ∀ v ∈ S, ∀ w ∈ S, ∀ p p', h v p = h w p' ↔ (v = w ∧ p = p') ∨
    ∃ i, (v, i) ∈ T ∧ p.1 i = 2 / 3 ∧ w = (D.partner (v, i)).1 ∧
      p' = permBlock (D.gluing (v, i)) p
  map_mem_boundary_iff : ∀ v ∈ S, ∀ p, (∃ k, (h v p).1 k = 0 ∨ (h v p).1 k = 2 / 3) ↔
    (∃ k, p.1 k = 0) ∨ ∃ i, (v, i) ∉ T ∧ p.1 i = 2 / 3

/-- One block fills itself. -/
theorem isPartialFilling_singleton (v : Fin g) :
    D.IsPartialFilling {v} ∅ (fun _ => false) fun _ => .id Block where
  fst_mem e he := he.elim
  partner_mem e he := he.elim
  ncard_tree := by simp
  connected v hv w hw := by
    rw [Finset.mem_singleton.1 hv, Finset.mem_singleton.1 hw]
  layer_partner e he := he.elim
  exists_map_eq q := ⟨v, Finset.mem_singleton_self v, q, rfl⟩
  map_eq_map_iff v hv w hw p p' := by
    simp [Finset.mem_singleton.1 hv, Finset.mem_singleton.1 hw]
  map_mem_boundary_iff v hv p := by simp [exists_or]

variable {D} {S : Finset (Fin g)} {T : Set (Fin g × Fin 4)} {lam : Fin g → Bool}
  {h : Fin g → C(Block, Block)}

/-- When edges with their ends in `T` join all vertices, one of them leaves each proper set of
vertices. -/
theorem exists_partner_notMem
    (hT : ∀ v w, Relation.ReflTransGen (fun x y => ∃ i, (x, i) ∈ T ∧ (D.partner (x, i)).1 = y) v w)
    (hS : S.Nonempty) (h : S ≠ Finset.univ) : ∃ e ∈ T, e.1 ∈ S ∧ (D.partner e).1 ∉ S := by
  obtain ⟨v, hv⟩ := hS
  by_contra! hcon
  refine h (Finset.eq_univ_of_forall fun w => ?_)
  induction hT v w with
  | refl => exact hv
  | tail _ h ih =>
    obtain ⟨i, hi, rfl⟩ := h
    exact hcon _ hi ih

variable (D) in
/-- The place of the vertex `u` in the filling to which the other end of `e` is attached. -/
def home (e : Fin g × Fin 4) (u : Fin g) : Fin g := if u = (D.partner e).1 then e.1 else u

variable (D) in
/-- The block over `u` in its place. -/
def attach (e : Fin g × Fin 4) (u : Fin g) : C(Block, Block) :=
  if u = (D.partner e).1 then (tuck e.2).comp (permMap (D.gluing e)⁻¹)
  else if u = e.1 then squeeze {e.2} else .id Block

theorem injective_attach (e : Fin g × Fin 4) (u : Fin g) : Function.Injective (D.attach e u) := by
  unfold attach
  split_ifs
  · exact (injective_tuck _).comp fun p q (h : permBlock _ p = permBlock _ q) =>
      (permBlock_inv_eq_iff.1 h).trans (permBlock_inv_eq_iff.1 rfl).symm
  · exact injective_squeeze _
  · exact Function.injective_id

/-- The new block and the squeezed one meet in a triangle. -/
theorem home_eq_and_attach_eq_iff {e : Fin g × Fin 4} (hne : e.1 ≠ (D.partner e).1) {u u' : Fin g}
    {p p' : Block} : (D.home e u = D.home e u' ∧ D.attach e u p = D.attach e u' p') ↔
      (u = u' ∧ p = p') ∨
        (u = e.1 ∧ u' = (D.partner e).1 ∧ p.1 e.2 = 2 / 3 ∧ p' = permBlock (D.gluing e) p) ∨
        (u = (D.partner e).1 ∧ u' = e.1 ∧ p.1 (D.partner e).2 = 2 / 3 ∧
          p' = permBlock (D.gluing (D.partner e)) p) := by
  by_cases hu1 : u = (D.partner e).1 <;> by_cases hu2 : u' = (D.partner e).1
  · subst hu1
    subst hu2
    simp [(injective_attach _ _).eq_iff, hne.symm]
  · subst hu1
    rw [home, home, if_pos rfl, if_neg hu2, attach, attach, if_pos rfl, if_neg hu2]
    simp only [hne.symm, Ne.symm hu2, false_and, true_and, false_or]
    rw [eq_comm]
    refine and_congr_right fun h1 => ?_
    rw [if_pos h1, ContinuousMap.comp_apply, tuck_eq_squeeze_iff, D.gluing_partner,
      ← D.gluing_apply]
    refine ⟨fun ⟨ha, hb⟩ => ⟨?_, hb.symm⟩, fun ⟨ha, hb⟩ => ⟨?_, hb.symm⟩⟩
    · rw [← hb] at ha
      exact ha
    · rw [hb]
      exact ha
  · subst hu2
    rw [home, home, if_pos rfl, if_neg hu1, attach, attach, if_pos rfl, if_neg hu1]
    simp only [hu1, hne.symm, false_and, true_and, or_false, false_or]
    refine and_congr_right fun h1 => ?_
    rw [if_pos h1, ContinuousMap.comp_apply, eq_comm, tuck_eq_squeeze_iff]
    exact and_congr_right fun _ => permBlock_inv_eq_iff
  · rw [home, home, if_neg hu1, if_neg hu2]
    simp only [hu1, hu2, false_and, and_false, or_false]
    refine and_congr_right fun h1 => ?_
    rw [h1, (injective_attach _ _).eq_iff]

namespace IsPartialFilling

variable (H : D.IsPartialFilling S T lam h) {e : Fin g × Fin 4} (he' : (D.partner e).1 ∉ S)
include H he'

theorem notMem_tree : e ∉ T := fun h1 => he' (H.fst_mem _ (H.partner_mem _ h1))

/-- The triangles along the tree stay in place. -/
theorem attach_eq_self {u : Fin g} {k : Fin 4} {p : Block} (hu : (u, k) ∈ T) (hp : p.1 k = 2 / 3) :
    D.home e u = u ∧ D.attach e u p = p := by
  have h1 : u ≠ (D.partner e).1 := fun h1 => he' (h1 ▸ H.fst_mem _ hu)
  refine ⟨if_neg h1, ?_⟩
  rw [attach, if_neg h1]
  split_ifs with h2
  · refine squeeze_eq_self p (k := k) ?_ hp
    rintro rfl
    subst h2
    exact H.notMem_tree he' hu
  · rfl

/-- No other points come to the triangles along the tree. -/
theorem mem_tree_of_attach {u : Fin g} {k : Fin 4} {p : Block} (hu : (D.home e u, k) ∈ T)
    (hp : (D.attach e u p).1 k = 2 / 3) : (u, k) ∈ T ∧ p.1 k = 2 / 3 := by
  by_cases h1 : u = (D.partner e).1
  · rw [home, if_pos h1] at hu
    rw [attach, if_pos h1, ContinuousMap.comp_apply] at hp
    have h2 : k ≠ e.2 := by
      rintro rfl
      exact H.notMem_tree he' hu
    linarith [le_tuck (i := e.2) (permMap (D.gluing e)⁻¹ p),
      apply_le_of_ne (tuck e.2 (permMap (D.gluing e)⁻¹ p)) h2]
  · rw [home, if_neg h1] at hu
    rw [attach, if_neg h1] at hp
    refine ⟨hu, ?_⟩
    split_ifs at hp with h2
    · exact ((squeeze_eq_two_thirds_iff p).1 hp).2
    · exact hp

/-- The identifications along the tree. -/
theorem exists_attach_iff {u u' : Fin g} {p p' : Block} :
    (∃ k, (D.home e u, k) ∈ T ∧ (D.attach e u p).1 k = 2 / 3 ∧
      D.home e u' = (D.partner (D.home e u, k)).1 ∧
      D.attach e u' p' = permBlock (D.gluing (D.home e u, k)) (D.attach e u p)) ↔
    ∃ k, (u, k) ∈ T ∧ p.1 k = 2 / 3 ∧ u' = (D.partner (u, k)).1 ∧
      p' = permBlock (D.gluing (u, k)) p := by
  refine exists_congr fun k => ⟨fun ⟨ha, hb, hc, hd⟩ => ?_, fun ⟨ha, hb, hc, hd⟩ => ?_⟩
  · obtain ⟨ha', hb'⟩ := H.mem_tree_of_attach he' ha hb
    obtain ⟨h2, h3⟩ := H.attach_eq_self he' ha' hb'
    rw [h2] at hc hd
    rw [h3] at hd
    have h4 : (D.attach e u' p').1 (D.partner (u, k)).2 = 2 / 3 := by
      rw [hd, ← D.gluing_apply, permBlock_apply, hb']
    have h5 : (D.home e u', (D.partner (u, k)).2) ∈ T := by
      rw [hc]
      exact H.partner_mem _ ha'
    obtain ⟨h6, h7⟩ := H.mem_tree_of_attach he' h5 h4
    obtain ⟨h8, h9⟩ := H.attach_eq_self he' h6 h7
    exact ⟨ha', hb', h8 ▸ hc, h9 ▸ hd⟩
  · obtain ⟨h2, h3⟩ := H.attach_eq_self he' ha hb
    have h4 : p'.1 (D.partner (u, k)).2 = 2 / 3 := by
      rw [hd, ← D.gluing_apply, permBlock_apply, hb]
    have h5 : (u', (D.partner (u, k)).2) ∈ T := by
      rw [hc]
      exact H.partner_mem _ ha
    obtain ⟨h6, h7⟩ := H.attach_eq_self he' h5 h4
    rw [h2, h3, h6, h7]
    exact ⟨ha, hb, hc, hd⟩

/-- The boundary consists of the faces and of the triangles at the free corners. -/
theorem attach_boundary_iff (hne : e.1 ≠ (D.partner e).1) (u : Fin g) (p : Block) :
    ((∃ k, (D.attach e u p).1 k = 0) ∨
      ∃ k, (D.home e u, k) ∉ T ∧ (D.attach e u p).1 k = 2 / 3) ↔
    (∃ k, p.1 k = 0) ∨ ∃ k, (u, k) ∉ insert e (insert (D.partner e) T) ∧ p.1 k = 2 / 3 := by
  by_cases h1 : u = (D.partner e).1
  · subst h1
    rw [home, attach, if_pos rfl, if_pos rfl, ContinuousMap.comp_apply]
    set q := permMap (D.gluing e)⁻¹ p
    have hq : ∀ k, q.1 k = p.1 (D.gluing e k) := fun k => rfl
    have h2 : (∃ k, (e.1, k) ∉ T ∧ (tuck e.2 q).1 k = 2 / 3) ↔ (tuck e.2 q).1 e.2 = 2 / 3 := by
      refine ⟨fun ⟨k, _, hk⟩ => ?_, fun h1 => ⟨e.2, H.notMem_tree he', h1⟩⟩
      by_cases h2 : k = e.2
      · exact h2 ▸ hk
      · linarith [apply_le_of_ne (tuck e.2 q) h2, le_tuck (i := e.2) q]
    have h3 : ∀ k, ((D.partner e).1, k) ∉ insert e (insert (D.partner e) T) ↔
        k ≠ D.gluing e e.2 := fun k => by
      rw [D.gluing_apply, not_iff_not]
      refine ⟨?_, fun h1 => .inr (.inl (h1 ▸ rfl))⟩
      rintro (h1 | h1 | h1)
      · exact absurd (congrArg Prod.fst h1) hne.symm
      · exact congrArg Prod.snd h1
      · exact absurd (H.fst_mem _ h1) he'
    rw [h2, tuck_boundary_iff]
    simp only [h3, hq]
    refine or_congr ((D.gluing e).surjective.exists (p := fun k => p.1 k = 0)).symm (Iff.trans ?_
      ((D.gluing e).surjective.exists (p := fun k => k ≠ D.gluing e e.2 ∧ p.1 k = 2 / 3)).symm)
    simp only [(D.gluing e).injective.ne_iff]
  · rw [home, attach, if_neg h1, if_neg h1]
    have h3 : ∀ k, (u, k) ∈ insert e (insert (D.partner e) T) ↔ (u = e.1 ∧ k = e.2) ∨ (u, k) ∈ T :=
      fun k => by
        rw [mem_insert_iff, mem_insert_iff, Prod.ext_iff, Prod.ext_iff]
        simp only [h1, false_and, false_or]
    simp only [h3]
    split_ifs with h2
    · simp only [squeeze_eq_zero_iff, squeeze_eq_two_thirds_iff, h2, true_and, not_or,
        mem_singleton_iff, and_assoc, and_left_comm]
    · simp only [h2, false_and, false_or, ContinuousMap.id_apply]

omit he' in
/-- A vertex is attached at a free corner. -/
theorem exists_insert (he : e.1 ∈ S) (he' : (D.partner e).1 ∉ S) :
    ∃ lam h, D.IsPartialFilling (insert (D.partner e).1 S) (insert e (insert (D.partner e) T)) lam
      h := by
  have hne : e.1 ≠ (D.partner e).1 := ne_of_mem_of_not_mem he he'
  have hhome : ∀ u ∈ insert (D.partner e).1 S, D.home e u ∈ S := fun u hu => by
    unfold home
    split_ifs with h1
    · exact he
    · exact (Finset.mem_insert.1 hu).resolve_left h1
  refine ⟨fun u => if u = (D.partner e).1 then D.flipLayer e (lam e.1) else lam u,
    fun u => (h (D.home e u)).comp (D.attach e u), ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun u hu p => ?_⟩
  · rintro f (rfl | rfl | hf)
    · exact Finset.mem_insert_of_mem he
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (H.fst_mem _ hf)
  · rintro f (rfl | rfl | hf)
    · exact .inr (.inl rfl)
    · exact .inl (D.partner_partner e)
    · exact .inr (.inr (H.partner_mem _ hf))
  · rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem fun h1 => he' (H.fst_mem _ h1),
      Finset.card_insert_of_notMem he']
    · have := H.ncard_tree
      omega
    · rintro (h1 | h1)
      · exact D.partner_ne e h1.symm
      · exact H.notMem_tree he' h1
  · have hold : ∀ v ∈ S, ∀ w ∈ S, Relation.ReflTransGen (fun x y => ∃ i,
        (x, i) ∈ insert e (insert (D.partner e) T) ∧ (D.partner (x, i)).1 = y) v w := by
      intro v hv w hw
      refine Relation.ReflTransGen.mono ?_ _ _ (H.connected v hv w hw)
      rintro x y ⟨i, hi, h1⟩
      exact ⟨i, .inr (.inr hi), h1⟩
    intro v hv w hw
    have hto := fun v hv => (hold v hv _ he).tail ⟨e.2, .inl rfl, rfl⟩
    have hfrom := fun v hv => (hold _ he v hv).head
      ⟨(D.partner e).2, .inr (.inl rfl), congrArg Prod.fst (D.partner_partner e)⟩
    rcases Finset.mem_insert.1 hv with rfl | hv <;> rcases Finset.mem_insert.1 hw with rfl | hw
    exacts [.refl, hfrom w hw, hto v hv, hold v hv w hw]
  · rintro f (rfl | rfl | hf)
    · rw [if_pos rfl, if_neg hne]
    · rw [D.partner_partner, if_neg hne, if_pos rfl]
      simp only [flipLayer, D.gluing_partner, Equiv.Perm.sign_inv]
      split_ifs <;> simp
    · have h1 : ∀ f ∈ T, f.1 ≠ (D.partner e).1 := fun f hf =>
        ne_of_mem_of_not_mem (H.fst_mem f hf) he'
      rw [if_neg (h1 _ (H.partner_mem _ hf)), if_neg (h1 f hf)]
      exact H.layer_partner f hf
  · intro q
    obtain ⟨v, hv, p, rfl⟩ := H.exists_map_eq q
    have h1 : v ≠ (D.partner e).1 := ne_of_mem_of_not_mem hv he'
    by_cases h2 : v = e.1
    · subst h2
      rcases le_total (p.1 e.2) (7 / 12) with h3 | h3
      · obtain ⟨p, rfl⟩ := exists_squeeze_eq (F := {e.2}) (q := p) (by simpa using h3)
        refine ⟨e.1, Finset.mem_insert_of_mem hv, p, ?_⟩
        rw [home, attach, if_neg h1, if_neg h1, if_pos rfl]
        rfl
      · obtain ⟨p, rfl⟩ := exists_tuck_eq h3
        refine ⟨_, Finset.mem_insert_self _ _, permBlock (D.gluing e) p, ?_⟩
        rw [home, attach, if_pos rfl, if_pos rfl]
        exact congrArg (fun p => h e.1 (tuck e.2 p)) (permBlock_inv_eq_iff.2 rfl)
    · refine ⟨v, Finset.mem_insert_of_mem hv, p, ?_⟩
      rw [home, attach, if_neg h1, if_neg h1, if_neg h2]
      rfl
  · intro u hu u' hu' p p'
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      H.map_eq_map_iff _ (hhome u hu) _ (hhome u' hu'), home_eq_and_attach_eq_iff hne,
      H.exists_attach_iff he', or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ((⟨rfl, rfl, ha, hb⟩ | ⟨rfl, rfl, ha, hb⟩) | ⟨k, hk, hb⟩)
      · exact ⟨e.2, .inl rfl, ha, rfl, hb⟩
      · exact ⟨_, .inr (.inl rfl), ha, (congrArg Prod.fst (D.partner_partner e)).symm, hb⟩
      · exact ⟨k, .inr (.inr hk), hb⟩
    · rintro ⟨k, hk | hk | hk, ha, hb, hc⟩
      · subst hk
        exact .inl (.inl ⟨rfl, hb, ha, hc⟩)
      · rw [hk] at hb hc
        obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hk
        exact .inl (.inr ⟨h3, hb.trans (congrArg Prod.fst (D.partner_partner e)), h4 ▸ ha, hc⟩)
      · exact .inr ⟨k, hk, ha, hb, hc⟩
  · rw [ContinuousMap.comp_apply, H.map_mem_boundary_iff _ (hhome u hu)]
    exact H.attach_boundary_iff he' hne u p

end IsPartialFilling

/-- **The blocks over a maximal subtree fill one block.**  The tree can be found among any edges
that join all vertices. -/
theorem exists_treeFilling_subset (hT : ∀ e ∈ T, D.partner e ∈ T)
    (hc : ∀ v w,
      Relation.ReflTransGen (fun x y => ∃ i, (x, i) ∈ T ∧ (D.partner (x, i)).1 = y) v w) :
    ∃ F : D.TreeFilling, F.tree ⊆ T := by
  obtain ⟨T', hT', lam, h, H⟩ : ∃ T' ⊆ T, ∃ lam h, D.IsPartialFilling Finset.univ T' lam h := by
    have key : ∀ n < g, ∃ S : Finset (Fin g), S.card = n + 1 ∧
        ∃ T' ⊆ T, ∃ lam h, D.IsPartialFilling S T' lam h := fun n => by
      induction n with
      | zero =>
        exact fun hg =>
          ⟨{⟨0, hg⟩}, rfl, ∅, empty_subset T, _, _, D.isPartialFilling_singleton _⟩
      | succ n ih =>
        intro hn
        obtain ⟨S, hS, T', hT', lam, h, H⟩ := ih (by omega)
        obtain ⟨e, heT, he, he'⟩ := exists_partner_notMem hc (S := S)
          (Finset.card_pos.1 (by omega)) (by rintro rfl; simp at hS; omega)
        exact ⟨_, by rw [Finset.card_insert_of_notMem he', hS], _,
          insert_subset heT (insert_subset (hT e heT) hT'), H.exists_insert he he'⟩
    obtain ⟨S, hS, H⟩ := key (g - 1) (by have := D.pos; omega)
    rwa [Finset.eq_univ_of_card S (by have := D.pos; simp; omega)] at H
  exact ⟨⟨T', lam, h, H.partner_mem, by simpa using H.ncard_tree,
    fun v w => H.connected v (Finset.mem_univ v) w (Finset.mem_univ w), H.layer_partner,
    fun q => (H.exists_map_eq q).imp fun v hv => hv.2,
    fun v w => H.map_eq_map_iff v (Finset.mem_univ v) w (Finset.mem_univ w),
    fun v => H.map_mem_boundary_iff v (Finset.mem_univ v)⟩, hT'⟩

/-- The blocks over every maximal subtree fill one block. -/
theorem exists_treeFilling_eq (hT : ∀ e ∈ T, D.partner e ∈ T) (hcard : T.ncard + 2 = 2 * g)
    (hc : ∀ v w,
      Relation.ReflTransGen (fun x y => ∃ i, (x, i) ∈ T ∧ (D.partner (x, i)).1 = y) v w) :
    ∃ F : D.TreeFilling, F.tree = T := by
  obtain ⟨F, hF⟩ := exists_treeFilling_subset hT hc
  exact ⟨F, eq_of_subset_of_ncard_le hF (by have := F.ncard_tree; omega)⟩

variable (D) in
/-- There is a maximal subtree whose blocks fill one block. -/
theorem nonempty_treeFilling : Nonempty D.TreeFilling :=
  (exists_treeFilling_subset (T := univ) (fun _ _ => trivial) fun v w =>
    Relation.ReflTransGen.mono (fun _ _ ⟨i, hi⟩ => ⟨i, trivial, hi⟩) _ _ (D.connected v w)).nonempty

end FundamentalShadowLink
