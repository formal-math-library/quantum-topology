import Canon.Lemmas.Supergeometry.Fock.WedgeSpan
import Canon.Lemmas.Supergeometry.Line.FermionInsertions
import Canon.Lemmas.Supergeometry.Line.MovingFrames

/-!
# Local bases of products of moving frames

## Main results

* `Supermanifold.LineBordism.MovingFrame.linearIndependent_coeff_iff`: the coefficients in moving
  frames are linearly independent if and only if the frames lie in different components.
* `Supermanifold.LineBordism.MovingFrame.exists_basis_near`: near every parameter products of moving
  frames are a basis of the Fock spaces.
* `Supermanifold.LineBordism.IsGluing.exists_basis`: for a glued bordism the frames can be chosen in
  the two parts.
-/

open TopologicalSpace Set Filter Topology Module FurtherTheory

noncomputable section

theorem List.exists_forall₂ {α β : Type*} {R : α → β → Prop} {L : List β}
    (h : ∀ b ∈ L, ∃ a, R a b) : ∃ L', List.Forall₂ R L' L := by
  induction L with
  | nil => exact ⟨[], .nil⟩
  | cons b L ih =>
    obtain ⟨⟨a, ha⟩, h⟩ := List.forall_mem_cons.1 h
    exact (ih h).imp' (a :: ·) fun _ => .cons ha

namespace Supermanifold.LineBordism

open LineFamily

variable {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S} {n : ℤ} {U V N : Opens S.space}
  {s : S.space}

namespace MovingFrame

variable {B : LineBordism Y₀ Y₁}

/-- The coefficients in moving frames are linearly independent if and only if the frames lie in
different components, also up to the exchange of the sheets. -/
theorem linearIndependent_coeff_iff {L : List (B.MovingFrame n.natAbs U)} {s : U} :
    (LinearIndependent ℝ fun i => (L.get i).coeff s) ↔
      (L.Pairwise fun p q => p.piece s ≠ q.piece s ∧ p.piece s ≠ -q.piece s) ∧
        ∀ p ∈ L, p.piece s ≠ -p.piece s := by
  refine ⟨fun h => ⟨List.pairwise_map.1 (pairwise_piece h), fun p hp e => ?_⟩, fun h => ?_⟩
  · obtain ⟨i, rfl⟩ := List.get_of_mem hp
    refine h.ne_zero i ?_
    rw [← chainEquiv_piece, Fock.Chain.of_eq_zero e, map_zero]
  · have h := (Fock.linearIndependent_of h.1 h.2).map' chainEquiv.toLinearMap (LinearEquiv.ker _)
    simpa only [Function.comp_def, LinearEquiv.coe_coe, chainEquiv_piece] using h

theorem linearIndependent_restrict (h : U ≤ V) {L : List (B.MovingFrame n.natAbs V)} {s : U}
    (hL : LinearIndependent ℝ fun i => (L.get i).coeff (Set.inclusion h s)) :
    LinearIndependent ℝ fun i => ((L.map (MovingFrame.restrict h)).get i).coeff s := by
  rw [linearIndependent_coeff_iff] at hL ⊢
  exact ⟨List.pairwise_map.2 hL.1, List.forall_mem_map.2 hL.2⟩

theorem linearIndependent_perm {L L' : List (B.MovingFrame n.natAbs U)} (h : L.Perm L') {s : U}
    (hL : LinearIndependent ℝ fun i => (L.get i).coeff s) :
    LinearIndependent ℝ fun i => (L'.get i).coeff s := by
  rw [linearIndependent_coeff_iff] at hL ⊢
  refine ⟨(h.pairwise_iff fun hpq => ?_).1 hL.1, fun p hp => hL.2 p (h.mem_iff.2 hp)⟩
  exact ⟨hpq.1.symm, fun e => hpq.2 (neg_eq_iff_eq_neg.2 e).symm⟩

/-- Moving frames with linearly independent coefficients keep this property for a while. -/
theorem eventually_linearIndependent {L : List (B.MovingFrame n.natAbs U)} {s : U}
    (h : LinearIndependent ℝ fun i => (L.get i).coeff s) :
    ∀ᶠ t in 𝓝 s.1, ∀ ht : t ∈ U, LinearIndependent ℝ fun i => (L.get i).coeff ⟨t, ht⟩ := by
  have hL : ∀ᶠ t in 𝓝 s, ∀ p ∈ L, IsNear (p.component s) (p.component t) :=
    (eventually_all_finite L.finite_toSet).2 fun p _ => p.eventually_isNear s
  rw [← U.isOpenEmbedding'.map_nhds_eq s, eventually_map]
  filter_upwards [hL, continuous_subtype_val.continuousAt.eventually
    (B.eventually_exists_isTransport s.1)] with t ht ⟨φ, hφ⟩ _
  have e {p} (hp : p ∈ L) : (hφ.isIso.copies n).iso.onPiece (p.piece s) = p.piece t :=
    congrArg (Sigma.mk p.1) ((hφ.piece _ _).1 (ht p hp))
  have hi := (hφ.isIso.copies n).iso.bijective_piece.1
  rw [linearIndependent_coeff_iff] at h ⊢
  refine ⟨h.1.imp_of_mem fun hp hq hpq => ?_, fun p hp => ?_⟩
  · rw [← e hp, ← e hq, ← (hφ.isIso.copies n).iso.piece_neg]
    exact ⟨hi.ne hpq.1, hi.ne hpq.2⟩
  · rw [← e hp, ← (hφ.isIso.copies n).iso.piece_neg]
    exact hi.ne (h.2 p hp)

/-- Moving frames whose product is an element of a basis have linearly independent coefficients. -/
theorem linearIndependent_of_basis {ι : Type} {L : ι → List (B.MovingFrame n.natAbs U)} {s : U}
    (hb : ∃ b : Basis ι ℝ (B.Fock n s.1), ∀ i, b i = wedge (L i) s) (i : ι) :
    LinearIndependent ℝ fun j => ((L i).get j).coeff s := by
  obtain ⟨b, hb⟩ := hb
  have h : Fock.wedge (fun p => p.piece s) (L i) ≠ 0 := fun h => b.ne_zero i
    ((hb i).trans ((congrArg _ h).trans (map_zero _)))
  have h := (Fock.linearIndependent_of_wedge_ne_zero h).map' chainEquiv.toLinearMap
    (LinearEquiv.ker _)
  simpa only [Function.comp_def, LinearEquiv.coe_coe, chainEquiv_piece] using h

theorem eventually_transport_wedge (L : List (B.MovingFrame n.natAbs U)) (s : U) :
    ∀ᶠ t in 𝓝 s.1, ∀ ht : t ∈ U, B.transport n s.1 t (wedge L s) = wedge L ⟨t, ht⟩ :=
  isFlat_wedge L s

/-- If every component contains one of the moving frames, then products of them are a basis of the
Fock spaces near the parameter. -/
theorem exists_basis (hs : s ∈ N) {P Q : Set (B.MovingFrame n.natAbs N)}
    (h : ∀ x : B.Pieces n s, ∃ p, (p ∈ P ∨ p ∈ Q) ∧
      (p.piece ⟨s, hs⟩ = x ∨ p.piece ⟨s, hs⟩ = -x)) :
    ∃ (ι : Type) (_ : Fintype ι) (L M : ι → List (B.MovingFrame n.natAbs N)),
      (∀ i, ∀ p ∈ L i, p ∈ P) ∧ (∀ i, ∀ p ∈ M i, p ∈ Q) ∧ ∀ᶠ t in 𝓝 s, ∀ ht : t ∈ N,
        ∃ b : Basis ι ℝ (B.Fock n t), ∀ i, b i = wedge (L i ++ M i) ⟨t, ht⟩ := by
  have hspan := congrArg (Submodule.map (Fock.Pieces.toSpace _)) (Fock.span_wedge h)
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2
    (Fock.Pieces.toSpace_surjective _)] at hspan
  obtain ⟨ι, _, b, hb⟩ := Fock.exists_basis_mem hspan
  choose _ hL' hb using hb
  choose L M hL hM hLM using hL'
  have hb i : b i = wedge (L i ++ M i) ⟨s, hs⟩ :=
    (hb i).symm.trans (congrArg _ (hLM i).symm)
  have h₂ : ∀ᶠ t in 𝓝 s, ∀ i (ht : t ∈ N), B.transport n s t (wedge (L i ++ M i) ⟨s, hs⟩) =
      wedge (L i ++ M i) ⟨t, ht⟩ := eventually_all.2 fun i => eventually_transport_wedge _ ⟨s, hs⟩
  refine ⟨ι, inferInstance, L, M, hL, hM, ((B.eventually_bijective_transport n s).and h₂).mono
    fun t h' ht => ⟨b.map (LinearEquiv.ofBijective _ h'.1), fun i => ?_⟩⟩
  exact (b.map_apply _ i).trans ((congrArg _ (hb i)).trans (h'.2 i ht))

/-- The coefficients of a product of moving frames in a basis of such products are constant for a
while. -/
theorem exists_eventually_eq_sum {ι : Type} [Fintype ι] {L : ι → List (B.MovingFrame n.natAbs U)}
    {s : U} (hb : ∃ b : Basis ι ℝ (B.Fock n s.1), ∀ i, b i = wedge (L i) s)
    (L' : List (B.MovingFrame n.natAbs U)) : ∃ c : ι → ℝ, ∀ᶠ t in 𝓝 s.1, ∀ ht : t ∈ U,
      wedge L' ⟨t, ht⟩ = ∑ i, c i • wedge (L i) ⟨t, ht⟩ := by
  obtain ⟨b, hb⟩ := hb
  have h : ∀ᶠ t in 𝓝 s.1, ∀ i (ht : t ∈ U), B.transport n s.1 t (wedge (L i) s) =
      wedge (L i) ⟨t, ht⟩ := eventually_all.2 fun i => eventually_transport_wedge _ s
  refine ⟨b.repr (wedge L' s), ((eventually_transport_wedge L' s).and h).mono fun t h ht => ?_⟩
  simp only [← h.1 ht, ← h.2 _ ht, ← map_smul, ← map_sum, ← hb, b.sum_repr]

section Image

variable {Z₀ Z₁ : LineObject S} {C : LineBordism Z₀ Z₁} {φ : Germ B.core C.core}

theorem IsImage.restrict_restrict {k : ℕ} {p : B.MovingFrame k V} {q : C.MovingFrame k V}
    (h : IsImage (.id S) φ p q) (hU : U ≤ V) :
    IsImage (.id S) φ (p.restrict hU) (q.restrict hU) :=
  ⟨h.1, fun t s e => h.2 (Set.inclusion hU t) (Set.inclusion hU s) e⟩

theorem exists_isImage_piece_eq (hφ : IsIsometricGerm (.id S) B.family C.family φ)
    (x : B.Pieces n s) : ∃ (N : Opens S.space) (hs : s ∈ N) (p : B.MovingFrame n.natAbs N)
      (q : C.MovingFrame n.natAbs N), IsImage (.id S) φ p q ∧ p.piece ⟨s, hs⟩ = x := by
  obtain ⟨N, hs, p, rfl⟩ := exists_piece_eq x
  obtain ⟨N', hN, q, hs', hq⟩ := exists_image hφ p ⟨s, hs⟩
  exact ⟨N', hs', p.restrict hN, q, hq, rfl⟩

/-- Near every parameter there are moving frames with images in all components. -/
theorem exists_frames (hφ : IsIsometricGerm (.id S) B.family C.family φ) (n : ℤ) (hs : s ∈ U) :
    ∃ (N : Opens S.space) (_ : N ≤ U) (hs : s ∈ N), ∀ x : B.Pieces n s,
      ∃ (p : B.MovingFrame n.natAbs N) (q : C.MovingFrame n.natAbs N),
        IsImage (.id S) φ p q ∧ p.piece ⟨s, hs⟩ = x := by
  choose W hW p q h hp using exists_isImage_piece_eq (n := n) (s := s) hφ
  have hr x : U ⊓ ⟨⋂ x, W x, isOpen_iInter_of_finite fun x => (W x).2⟩ ≤ W x :=
    inf_le_right.trans (iInter_subset _ x)
  exact ⟨_, inf_le_left, ⟨hs, mem_iInter.2 hW⟩,
    fun x => ⟨_, _, (h x).restrict_restrict (hr x), hp x⟩⟩

end Image

theorem exists_basis_restrict {ι : Type} {L : ι → List (B.MovingFrame n.natAbs V)} (h : U ≤ V)
    (t : U) (hb : ∃ b : Basis ι ℝ (B.Fock n t.1), ∀ i, b i = wedge (L i) ⟨t, h t.2⟩) :
    ∃ b : Basis ι ℝ (B.Fock n t.1), ∀ i, b i = wedge ((L i).map (.restrict h)) t :=
  hb.imp fun _ hb i => (hb i).trans (wedge_map_restrict h (L i) t).symm

/-- Near every parameter products of moving frames with images are a basis of the Fock spaces. -/
theorem exists_basis_isImage {Z₀ Z₁ : LineObject S} {C : LineBordism Z₀ Z₁} {φ : Germ B.core C.core}
    (hφ : IsIsometricGerm (.id S) B.family C.family φ) (n : ℤ) (hs : s ∈ U) :
    ∃ (N : Opens S.space) (_ : N ≤ U) (ι : Type) (_ : Fintype ι)
      (L : ι → List (B.MovingFrame n.natAbs N)) (M : ι → List (C.MovingFrame n.natAbs N)), s ∈ N ∧
        (∀ i, List.Forall₂ (IsImage (.id S) φ) (L i) (M i)) ∧
        ∀ t : N, ∃ b : Basis ι ℝ (B.Fock n t.1), ∀ i, b i = wedge (L i) t := by
  have h := exists_frames hφ n hs
  obtain ⟨N, hN, hs, hp⟩ := h
  let P : Set (B.MovingFrame n.natAbs N) :=
    {p | ∃ q : C.MovingFrame n.natAbs N, IsImage (.id S) φ p q}
  have h := exists_basis hs (P := P) (Q := P) fun x =>
    let ⟨p, q, hq, e⟩ := hp x
    ⟨p, .inl ⟨q, hq⟩, .inl e⟩
  obtain ⟨ι, hι, L, M, hL, hM, h⟩ := h
  choose L' hL' using fun i => List.exists_forall₂ (List.forall_mem_append.2 ⟨hL i, hM i⟩)
  have h' := exists_opens h
  obtain ⟨W, hW, h'⟩ := h'
  have hr : N ⊓ W ≤ N := inf_le_left
  exact ⟨N ⊓ W, hr.trans hN, ι, hι, fun i => (L i ++ M i).map (.restrict hr),
    fun i => (L' i).map (.restrict hr), ⟨hs, hW⟩, fun i => List.forall₂_map_left_iff.2
      (List.forall₂_map_right_iff.2 ((hL' i).flip.imp fun _ _ h => IsImage.restrict_restrict h hr)),
    fun t => exists_basis_restrict hr t (h' t.1 t.2.2 t.2.1)⟩

/-- Near every parameter products of moving frames are a basis of the Fock spaces. -/
theorem exists_basis_near (B : LineBordism Y₀ Y₁) (n : ℤ) (hs : s ∈ U) :
    ∃ (N : Opens S.space) (_ : N ≤ U) (ι : Type) (_ : Fintype ι)
      (L : ι → List (B.MovingFrame n.natAbs N)), s ∈ N ∧
        ∀ t : N, ∃ b : Basis ι ℝ (B.Fock n t.1), ∀ i, b i = wedge (L i) t := by
  have h := exists_basis_isImage (isIsometricGerm_id B.family B.core) n hs
  obtain ⟨N, hN, ι, hι, L, -, hs, -, h⟩ := h
  exact ⟨N, hN, ι, hι, L, hs, h⟩

/-- Let `q` be a moving frame in a component whose double cover is trivial.  Near every parameter
there is a basis of products of frames with `q`, or without it but independent of it. -/
theorem exists_basis_append (q : B.MovingFrame n.natAbs U) (hs : s ∈ U)
    (hq : q.piece ⟨s, hs⟩ ≠ -q.piece ⟨s, hs⟩) : ∃ (N : Opens S.space) (hN : N ≤ U) (ι : Type)
      (_ : Fintype ι) (K M : ι → List (B.MovingFrame n.natAbs N)), s ∈ N ∧
        (∀ i, M i = [] ∨ M i = [q.restrict hN]) ∧
        (∀ i t, LinearIndependent ℝ fun j => ((K i ++ [q.restrict hN]).get j).coeff t) ∧
        ∀ t : N, ∃ b : Basis ι ℝ (B.Fock n t.1), ∀ i, b i = wedge (K i ++ M i) t := by
  have h := exists_frames (isIsometricGerm_id B.family B.core) n hs
  obtain ⟨N, hN, hs, hp⟩ := h
  let q' := q.restrict hN
  have h := exists_basis hs (P := {p | p.piece ⟨s, hs⟩ ≠ q'.piece ⟨s, hs⟩ ∧
    p.piece ⟨s, hs⟩ ≠ -q'.piece ⟨s, hs⟩}) (Q := {q'}) fun x => by
      obtain ⟨p, -, -, rfl⟩ := hp x
      by_cases h : p.piece ⟨s, hs⟩ = q'.piece ⟨s, hs⟩ ∨ p.piece ⟨s, hs⟩ = -q'.piece ⟨s, hs⟩
      · exact ⟨q', .inr rfl, h.imp Eq.symm fun e => (neg_eq_iff_eq_neg.2 e).symm⟩
      · exact ⟨p, .inl (not_or.1 h), .inl rfl⟩
  obtain ⟨ι, hι, K, M, hK, hM, h⟩ := h
  have h₀ := h.self_of_nhds
  have hi i := linearIndependent_coeff_iff.1 (linearIndependent_of_basis (s := ⟨s, hs⟩) (h₀ hs) i)
  have hM' i : M i = [] ∨ M i = [q'] := by
    have h := (List.pairwise_append.1 (hi i).1).2.1
    have e : M i = _ := List.eq_replicate_of_mem (hM i)
    rw [e, List.pairwise_replicate] at h
    exact (Nat.le_one_iff_eq_zero_or_eq_one.1 (h.resolve_right fun h => h.1 rfl)).imp
      List.length_eq_zero_iff.1 fun h => e.trans (congrArg (List.replicate · q') h)
  have h' i : LinearIndependent ℝ fun j => ((K i ++ [q']).get j).coeff ⟨s, hs⟩ :=
    linearIndependent_coeff_iff.2 ⟨List.pairwise_append.2 ⟨(List.pairwise_append.1 (hi i).1).1,
      List.pairwise_singleton _ _, fun p hp _ h => List.mem_singleton.1 h ▸ hK i p hp⟩,
        List.forall_mem_append.2 ⟨(List.forall_mem_append.1 (hi i).2).1,
          List.forall_mem_singleton.2 hq⟩⟩
  have h' := h.and (eventually_all.2 fun i => eventually_linearIndependent (h' i))
  have h' := exists_opens h'
  obtain ⟨W, hW, h'⟩ := h'
  refine ⟨N ⊓ W, inf_le_left.trans hN, ι, hι, fun i => (K i).map (.restrict inf_le_left),
    fun i => (M i).map (.restrict inf_le_left), ⟨hs, hW⟩, fun i => ?_, fun i t => ?_, fun t => ?_⟩
  · exact (hM' i).imp (congrArg (List.map _)) (congrArg (List.map _))
  · have h := linearIndependent_restrict (inf_le_left : N ⊓ W ≤ N) (s := t)
      ((h' t.1 t.2.2).2 i t.2.1)
    rw [List.map_append] at h
    exact h
  · have h := exists_basis_restrict (inf_le_left : N ⊓ W ≤ N) t ((h' t.1 t.2.2).1 t.2.1)
    simpa only [List.map_append] using h

end MovingFrame

variable {Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
  {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}

open MovingFrame

/-- Near every parameter a glued bordism has a basis of products of frames of the two parts. -/
theorem IsGluing.exists_basis (h : IsGluing g₁ g₂) (n : ℤ) (hs : s ∈ U) :
    ∃ (N : Opens S.space) (_ : N ≤ U) (ι : Type) (_ : Fintype ι)
      (L₂ : ι → List (B₂.MovingFrame n.natAbs N)) (L₁ : ι → List (B₁.MovingFrame n.natAbs N))
      (M₂ M₁ : ι → List (B.MovingFrame n.natAbs N)), s ∈ N ∧
        (∀ i, List.Forall₂ (IsImage (.id S) g₂) (L₂ i) (M₂ i)) ∧
        (∀ i, List.Forall₂ (IsImage (.id S) g₁) (L₁ i) (M₁ i)) ∧
        ∀ t : N, ∃ b : Basis ι ℝ (B.Fock n t.1), ∀ i, b i = wedge (M₂ i ++ M₁ i) t := by
  let P (N : Opens S.space) : Set (B.MovingFrame n.natAbs N) :=
    {q | ∃ p : B₂.MovingFrame n.natAbs N, IsImage (.id S) g₂ p q}
  let Q (N : Opens S.space) : Set (B.MovingFrame n.natAbs N) :=
    {q | ∃ p : B₁.MovingFrame n.natAbs N, IsImage (.id S) g₁ p q}
  have key (x : B.Pieces n s) : ∃ (N : Opens S.space) (hs : s ∈ N) (q : B.MovingFrame n.natAbs N),
      (q ∈ P N ∨ q ∈ Q N) ∧ q.piece ⟨s, hs⟩ = x := by
    obtain ⟨y | y, rfl⟩ := ((h.pieces s).copies n).surjective x
    · obtain ⟨N, hs, p, q, hq, rfl⟩ := exists_isImage_piece_eq h.1.2 y
      exact ⟨N, hs, q, .inl ⟨p, hq⟩, (hq.map_piece h.1.2 ⟨s, hs⟩ hs).symm⟩
    · obtain ⟨N, hs, p, q, hq, rfl⟩ := exists_isImage_piece_eq h.1.1 y
      exact ⟨N, hs, q, .inr ⟨p, hq⟩, (hq.map_piece h.1.1 ⟨s, hs⟩ hs).symm⟩
  choose N hN q hq e using key
  let W : Opens S.space := ⟨⋂ x, N x, isOpen_iInter_of_finite fun x => (N x).2⟩
  have hW x : W ≤ N x := iInter_subset _ x
  have hsW : s ∈ U ⊓ W := ⟨hs, mem_iInter.2 hN⟩
  have h' := MovingFrame.exists_basis hsW (P := P _) (Q := Q _) fun x =>
    ⟨(q x).restrict (inf_le_right.trans (hW x)), (hq x).imp
      (fun ⟨p, hp⟩ => ⟨p.restrict (inf_le_right.trans (hW x)), hp.restrict_restrict _⟩)
      (fun ⟨p, hp⟩ => ⟨p.restrict (inf_le_right.trans (hW x)), hp.restrict_restrict _⟩), .inl (e x)⟩
  obtain ⟨ι, hι, M₂, M₁, h₂, h₁, h'⟩ := h'
  choose L₂ hL₂ using fun i => List.exists_forall₂ (h₂ i)
  choose L₁ hL₁ using fun i => List.exists_forall₂ (h₁ i)
  have h' := exists_opens h'
  obtain ⟨V, hV, h'⟩ := h'
  have hr : U ⊓ W ⊓ V ≤ U ⊓ W := inf_le_left
  refine ⟨U ⊓ W ⊓ V, hr.trans inf_le_left, ι, hι, fun i => (L₂ i).map (.restrict hr),
    fun i => (L₁ i).map (.restrict hr), fun i => (M₂ i).map (.restrict hr),
    fun i => (M₁ i).map (.restrict hr), ⟨hsW, hV⟩, fun i => ?_, fun i => ?_, fun t => ?_⟩
  · exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      ((hL₂ i).imp fun _ _ h => h.restrict_restrict hr))
  · exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      ((hL₁ i).imp fun _ _ h => h.restrict_restrict hr))
  · have h := exists_basis_restrict hr t (h' t.1 t.2.2 t.2.1)
    simpa only [List.map_append] using h

end Supermanifold.LineBordism

end
