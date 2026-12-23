/-
Relabellings of gluings keep the state sum.
-/
import Canon.Lemmas.RelativeModular.StateSum.Gluing.Basic
import Canon.Lemmas.RelativeModular.StateSum.SideContraction
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Abel

/-!
# Relabelled gluings

Two gluings are relabellings of each other when their edges, tetrahedra and faces correspond up
to reversed edges, even renumberings of the tetrahedra, exchanged sides and other first vertices
of the faces. The contraction of corresponding states is the same, as it sees only the tensor of
the dual vectors at each face, and so is the state sum. A factor at a face is carried along when
the frame of that face is kept.

## Main definitions

* `RelativeModular.Gluing.Relabelling`.
* `RelativeModular.SixJSystem.copairing`: the tensor of the dual vectors of three colours.

## Main results

* `RelativeModular.SixJSystem.gluingContraction_relabel`, `gluingValue_relabel`.
* `RelativeModular.SixJSystem.gluingValueWith_relabel`: with a factor at each face.
-/

open scoped TensorProduct

namespace RelativeModular

universe u₁ u₂ w₁ w

/-- A relabelling of a gluing as another one: the edges, tetrahedra and faces correspond, with
the edges that are reversed, an even renumbering of each tetrahedron, which turns its frames by
`turn`, and the faces whose sides are exchanged. -/
structure Gluing.Relabelling (K K' : Gluing) where
  /-- The edges correspond. -/
  edge : K.Edge ≃ K'.Edge
  /-- The reversed edges. -/
  reversed : K.Edge → Bool
  /-- The tetrahedra correspond. -/
  tet : K.Tet ≃ K'.Tet
  /-- The renumberings of the tetrahedra. -/
  perm : K.Tet → Equiv.Perm (Fin 4)
  /-- The turns of the frames. -/
  turn : K.Tet → Fin 4 → Fin 3
  /-- The renumberings are even. -/
  perm_faceFrame : ∀ t a j, perm t (faceFrame a j) = faceFrame (perm t a) (j + turn t a)
  /-- The faces correspond. -/
  face : K.Face ≃ K'.Face
  /-- The faces with exchanged sides. -/
  swapped : K.Face → Bool
  /-- The darts correspond. -/
  dart_eq : ∀ t a b, a ≠ b → K'.dart (tet t) (perm t a) (perm t b) =
    (edge (K.dart t a b).1, xor (reversed (K.dart t a b).1) (K.dart t a b).2)
  /-- The sides correspond. -/
  side_eq : ∀ f s, K'.side (face f, xor (swapped f) s) =
    (tet (K.side (f, s)).1, perm (K.side (f, s)).1 (K.side (f, s)).2)
  /-- The matchings of the faces correspond. -/
  shift_eq : ∀ f, K'.shift (face f) = K.shift f +
    turn (K.side (f, false)).1 (K.side (f, false)).2 +
      turn (K.side (f, true)).1 (K.side (f, true)).2

/-- The vertices of the standard boundary of a face are different. -/
theorem faceFrame_ne : ∀ (a : Fin 4) (i : Fin 3), faceFrame a i ≠ faceFrame a (i + 1) := by
  decide

namespace SixJSystem

variable {k : Type w} [Field k] {G : Type w₁} [AddCommGroup G] {X : Set G}
  (S : SixJSystem.{u₁, u₂, w₁, w} k G X)

/-- Two iterates of the change of the first vertex compose. -/
theorem rot_iterate_add (a b : Fin 3) (v : S.Vec) :
    S.rot^[a] (S.rot^[b] v) = S.rot^[(a + b : Fin 3)] v := by
  fin_cases a <;> fin_cases b <;> simp [S.rot_rot_rot]

/-- The tensor of the dual vectors of three colours. -/
noncomputable def copairing (x y z : S.Colour) : S.Vec ⊗[k] S.Vec :=
  ∑ r, S.vec x y z r ⊗ₜ covec S x y z r

/-- The maps `rot^[a]` and `rot^[b]` on the two factors. -/
noncomputable def rotPair (a b : Fin 3) : S.Vec ⊗[k] S.Vec →ₗ[k] S.Vec ⊗[k] S.Vec :=
  TensorProduct.map (S.rot.toLinearMap ^ (a : ℕ)) (S.rot.toLinearMap ^ (b : ℕ))

theorem rotPair_tmul (a b : Fin 3) (u v : S.Vec) :
    S.rotPair a b (u ⊗ₜ v) = S.rot^[a] u ⊗ₜ S.rot^[b] v := by
  simp [rotPair, Module.End.coe_pow]

theorem rotPair_rotPair (a b a' b' : Fin 3) (T : S.Vec ⊗[k] S.Vec) :
    S.rotPair a b (S.rotPair a' b' T) = S.rotPair (a + a') (b + b') T := by
  induction T with
  | zero => simp
  | tmul u v => simp [rotPair_tmul, rot_iterate_add]
  | add T T' h h' => simp [h, h']

theorem rotPair_zero (T : S.Vec ⊗[k] S.Vec) : S.rotPair 0 0 T = T := by
  induction T with
  | zero => simp
  | tmul u v => simp [rotPair_tmul]
  | add T T' h h' => simp [h, h']

theorem comm_rotPair (a b : Fin 3) (T : S.Vec ⊗[k] S.Vec) :
    TensorProduct.comm k _ _ (S.rotPair a b T) =
      S.rotPair b a (TensorProduct.comm k _ _ T) := by
  induction T with
  | zero => simp
  | tmul u v => simp [rotPair_tmul]
  | add T T' h h' => simp [h, h']

/-- The tensor at another first vertex. -/
theorem copairing_rotate (x : Fin 3 → S.Colour) (j : Fin 3) :
    S.copairing (x j) (x (j + 1)) (x (j + 2)) =
      S.rotPair j (-j) (S.copairing (x 0) (x 1) (x 2)) := by
  have h : ∀ x y z, S.copairing y z x = S.rotPair 1 2 (S.copairing x y z) := fun x y z => by
    refine (S.copairing_rot x y z).trans ?_
    simp only [copairing, map_sum, rotPair_tmul]
    refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
    exact S.rot.injective (by simp [S.rot_rot_rot])
  fin_cases j
  · exact (S.rotPair_zero _).symm
  · exact h _ _ _
  · refine (h _ _ _).trans ((congrArg _ (h _ _ _)).trans ?_)
    exact S.rotPair_rotPair 1 2 1 2 _

/-- The tensor seen from the other side. -/
theorem copairing_reverse (x y z : S.Colour) :
    S.copairing (S.flip z) (S.flip y) (S.flip x) =
      TensorProduct.comm k _ _ (S.copairing x y z) := by
  simpa [copairing] using S.copairing_swap x y z

variable {K K' : Gluing} (R : Gluing.Relabelling K K')

/-- The colour of an edge, moved along a relabelling. -/
def relabelColour (c : K.Edge → S.Colour) (e : K'.Edge) : S.Colour :=
  bif R.reversed (R.edge.symm e) then S.flip (c (R.edge.symm e)) else c (R.edge.symm e)

theorem relabelColour_edge (c : K.Edge → S.Colour) (e : K.Edge) :
    S.relabelColour R c (R.edge e) = bif R.reversed e then S.flip (c e) else c e := by
  simp [relabelColour]

/-- Corresponding darts have the same colour. -/
theorem dartColour_relabelColour (c : K.Edge → S.Colour) (a : K.Edge × Bool) :
    S.dartColour (S.relabelColour R c) (R.edge a.1, xor (R.reversed a.1) a.2) =
      S.dartColour c a := by
  obtain ⟨e, b⟩ := a
  cases h : R.reversed e <;> cases b <;>
    simp [dartColour, relabelColour_edge, h, S.flip_flip _]

/-- Corresponding tetrahedra have the same colours. -/
theorem tetColour_relabel (c : K.Edge → S.Colour) (t : K.Tet) {a b : Fin 4} (h : a ≠ b) :
    S.tetColour K' (S.relabelColour R c) (R.tet t) (R.perm t a) (R.perm t b) =
      S.tetColour K c t a b := by
  rw [tetColour, R.dart_eq t a b h]
  exact S.dartColour_relabelColour R c _

/-- The colours of a frame of a relabelled tetrahedron. -/
theorem tetColour_relabel_faceFrame (c : K.Edge → S.Colour) (t : K.Tet) (a : Fin 4) (i : Fin 3) :
    S.tetColour K' (S.relabelColour R c) (R.tet t) (faceFrame (R.perm t a) i)
        (faceFrame (R.perm t a) (i + 1)) =
      S.tetColour K c t (faceFrame a (i - R.turn t a)) (faceFrame a (i - R.turn t a + 1)) := by
  rw [← S.tetColour_relabel R c t (faceFrame_ne a _), R.perm_faceFrame, R.perm_faceFrame,
    sub_add_cancel, sub_add_eq_add_sub, sub_add_cancel]

/-- The colours of the second side of a face. -/
theorem tetColour_side_true (K : Gluing) (c : K.Edge → S.Colour) (f : K.Face) (j : Fin 3) :
    S.tetColour K c (K.side (f, true)).1 (faceFrame (K.side (f, true)).2 j)
        (faceFrame (K.side (f, true)).2 (j + 1)) =
      S.flip (S.faceColour K c f (K.shift f - j - 1)) := by
  have h := congrArg (S.dartColour c) (K.side_dart f (K.shift f - j - 1))
  rw [K.dart_swap (K.side (f, false)).1 _ _ (faceFrame_ne _ _), dartColour_dartRev] at h
  rw [show K.shift f - (K.shift f - j - 1) - 1 = j by abel,
    show K.shift f - (K.shift f - j - 1) = j + 1 by abel] at h
  exact h

/-- The tensor of the dual vectors at a relabelled face, seen in the old frames. -/
theorem copairing_relabel (c : K.Edge → S.Colour) (f : K.Face) :
    ∑ r, S.rot^[R.turn (K.side (f, false)).1 (K.side (f, false)).2]
          (S.faceVector K' (S.relabelColour R c) (R.face f) r (R.swapped f)) ⊗ₜ[k]
        S.rot^[R.turn (K.side (f, true)).1 (K.side (f, true)).2]
          (S.faceVector K' (S.relabelColour R c) (R.face f) r (!R.swapped f)) =
      ∑ r, S.faceVector K c f r false ⊗ₜ[k] S.faceVector K c f r true := by
  have hK : ∑ r, S.faceVector K c f r false ⊗ₜ[k] S.faceVector K c f r true =
      S.rotPair 0 (-K.shift f)
        (S.copairing (S.faceColour K c f 0) (S.faceColour K c f 1) (S.faceColour K c f 2)) := by
    simp [copairing, map_sum, rotPair_tmul, faceVector]
    rfl
  rw [hK]
  have hF := R.side_eq f (R.swapped f)
  set n₀ := R.turn (K.side (f, false)).1 (K.side (f, false)).2
  set n₁ := R.turn (K.side (f, true)).1 (K.side (f, true)).2
  rw [Bool.xor_self] at hF
  cases hs : R.swapped f
  · rw [hs] at hF
    have hc : ∀ i, S.faceColour K' (S.relabelColour R c) (R.face f) i =
        S.faceColour K c f (i - n₀) := fun i => by
      simp only [faceColour, hF]
      exact S.tetColour_relabel_faceFrame R c _ _ i
    calc ∑ r, _
        = S.rotPair n₀ (n₁ + -K'.shift (R.face f)) (S.copairing
            (S.faceColour K' (S.relabelColour R c) (R.face f) 0)
            (S.faceColour K' (S.relabelColour R c) (R.face f) 1)
            (S.faceColour K' (S.relabelColour R c) (R.face f) 2)) := by
          simp [copairing, map_sum, rotPair_tmul, faceVector, ← rot_iterate_add]
          rfl
      _ = _ := by
          rw [hc, hc, hc, zero_sub, sub_eq_neg_add (1 : Fin 3), sub_eq_neg_add (2 : Fin 3),
            copairing_rotate, rotPair_rotPair, R.shift_eq, add_neg_cancel, neg_neg]
          congr 2
          abel
  · rw [hs] at hF
    have hc : ∀ i, S.faceColour K' (S.relabelColour R c) (R.face f) i =
        S.flip (S.faceColour K c f (K.shift f + n₁ - i - 1)) := fun i => by
      simp only [faceColour, hF]
      refine (S.tetColour_relabel_faceFrame R c _ _ i).trans
        ((S.tetColour_side_true K c f _).trans ?_)
      congr 2
      abel
    calc ∑ r, _
        = TensorProduct.comm k _ _ (S.rotPair n₁ (n₀ + -K'.shift (R.face f)) (S.copairing
            (S.faceColour K' (S.relabelColour R c) (R.face f) 0)
            (S.faceColour K' (S.relabelColour R c) (R.face f) 1)
            (S.faceColour K' (S.relabelColour R c) (R.face f) 2))) := by
          simp [copairing, map_sum, rotPair_tmul, faceVector, ← rot_iterate_add]
          rfl
      _ = _ := by
          set j := K.shift f + n₁
          rw [hc, hc, hc,
            show j - 0 - 1 = j + 2 from (by decide : ∀ j : Fin 3, j - 0 - 1 = j + 2) j,
            show j - 1 - 1 = j + 1 from (by decide : ∀ j : Fin 3, j - 1 - 1 = j + 1) j,
            show j - 2 - 1 = j from (by decide : ∀ j : Fin 3, j - 2 - 1 = j) j,
            copairing_reverse, copairing_rotate, comm_rotPair, TensorProduct.comm_comm,
            rotPair_rotPair, R.shift_eq]
          simp only [j]
          congr 2 <;> (simp only [n₀, n₁]; abel)

/-- The tensor at a face whose frame is kept. -/
theorem copairing_relabel_of_rigid (c : K.Edge → S.Colour) {f : K.Face}
    (hs : R.swapped f = false) (hn : R.turn (K.side (f, false)).1 (K.side (f, false)).2 = 0)
    (φ : ℕ → k) :
    ∑ r : Fin (S.faceRank K' (S.relabelColour R c) (R.face f)), φ r •
        S.rot^[R.turn (K.side (f, false)).1 (K.side (f, false)).2]
          (S.faceVector K' (S.relabelColour R c) (R.face f) r (R.swapped f)) ⊗ₜ[k]
        S.rot^[R.turn (K.side (f, true)).1 (K.side (f, true)).2]
          (S.faceVector K' (S.relabelColour R c) (R.face f) r (!R.swapped f)) =
      ∑ r : Fin (S.faceRank K c f), φ r • S.faceVector K c f r false ⊗ₜ[k]
        S.faceVector K c f r true := by
  have hF := R.side_eq f (R.swapped f)
  rw [Bool.xor_self, hs] at hF
  have hc : ∀ i, S.faceColour K' (S.relabelColour R c) (R.face f) i = S.faceColour K c f i :=
    fun i => by
      simp only [faceColour, hF]
      simpa [hn] using S.tetColour_relabel_faceFrame R c (K.side (f, false)).1
        (K.side (f, false)).2 i
  have key : ∀ (x y z x' y' z' : S.Colour), x' = x → y' = y → z' = z → ∀ a : Fin 3,
      ∑ r : Fin (S.rank x' y' z'), φ r • S.vec x' y' z' r ⊗ₜ[k] S.rot^[a] (S.covec x' y' z' r) =
        ∑ r : Fin (S.rank x y z), φ r • S.vec x y z r ⊗ₜ[k] S.rot^[a] (S.covec x y z r) := by
    rintro x y z _ _ _ rfl rfl rfl a
    rfl
  refine Eq.trans ?_ (key _ _ _ _ _ _ (hc 0) (hc 1) (hc 2) (-K.shift f))
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [hs, Bool.not_false, hn, faceVector, rot_iterate_add, R.shift_eq, add_zero]
  congr 3
  abel_nf

open Classical in
/-- The sum over the dual vectors at a relabelled state, with a factor at each face. -/
theorem sum_prod_symbol_relabel (c : K.Edge → S.Colour) (φ : ∀ f, Fin (S.faceRank K c f) → k)
    (φ' : ∀ f, Fin (S.faceRank K' (S.relabelColour R c) f) → k)
    (h : ∀ f, ∑ r, φ' (R.face f) r •
          S.rot^[R.turn (K.side (f, false)).1 (K.side (f, false)).2]
            (S.faceVector K' (S.relabelColour R c) (R.face f) r (R.swapped f)) ⊗ₜ[k]
          S.rot^[R.turn (K.side (f, true)).1 (K.side (f, true)).2]
            (S.faceVector K' (S.relabelColour R c) (R.face f) r (!R.swapped f)) =
        ∑ r, φ f r • S.faceVector K c f r false ⊗ₜ[k] S.faceVector K c f r true) :
    ∑ r : ∀ f, Fin (S.faceRank K' (S.relabelColour R c) f), (∏ f, φ' f (r f)) *
        ∏ t, S.symbol (S.tetColour K' (S.relabelColour R c) t) (fun a =>
          S.faceVector K' (S.relabelColour R c) _ (r (K'.side.symm (t, a)).1)
            (K'.side.symm (t, a)).2) =
      ∑ r : ∀ f, Fin (S.faceRank K c f), (∏ f, φ f (r f)) *
        ∏ t, S.symbol (S.tetColour K c t) fun a =>
          S.faceVector K c _ (r (K.side.symm (t, a)).1) (K.side.symm (t, a)).2 := by
  let c' := S.relabelColour R c
  let m : K.Tet → MultilinearMap k (fun _ : Fin 4 => S.Vec) k :=
    fun t => S.symbol (S.tetColour K c t)
  let n : K.Face → Bool → Fin 3 := fun f s => R.turn (K.side (f, s)).1 (K.side (f, s)).2
  let W : ∀ f, Fin (S.faceRank K' c' (R.face f)) → Bool → S.Vec := fun f r s =>
    S.rot^[n f s] (S.faceVector K' c' (R.face f) r (xor (R.swapped f) s))
  have hterm : ∀ r : ∀ f, Fin (S.faceRank K' c' f),
      (∏ t, S.symbol (S.tetColour K' c' t) fun a =>
        S.faceVector K' c' _ (r (K'.side.symm (t, a)).1) (K'.side.symm (t, a)).2) =
      ∏ t, m t fun a => W (K.side.symm (t, a)).1 (r (R.face (K.side.symm (t, a)).1))
        (K.side.symm (t, a)).2 := by
    intro r
    rw [← R.tet.prod_comp]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← S.symbol_relabel (S.tetColour K' c' (R.tet t))
      (fun a b hab => S.tetColour_swap K' c' _ hab) (R.perm t) (R.turn t) (R.perm_faceFrame t),
      S.symbol_congr _ (S.tetColour K c t) fun a b hab => S.tetColour_relabel R c t hab]
    refine congrArg _ (funext fun a => ?_)
    obtain ⟨⟨f, s⟩, hfs⟩ := K.side.surjective (t, a)
    have e : (R.tet t, R.perm t a) = K'.side (R.face f, xor (R.swapped f) s) := by
      rw [R.side_eq, hfs]
    have e₂ : ∀ q, q = (f, s) → S.rot^[n f s] (S.faceVector K' c' (R.face f) (r (R.face f))
        (xor (R.swapped f) s)) = W q.1 (r (R.face q.1)) q.2 := by
      rintro _ rfl
      rfl
    have e₁ : ∀ q, q = (R.face f, xor (R.swapped f) s) →
        S.faceVector K' c' q.1 (r q.1) q.2 = S.faceVector K' c' (R.face f) (r (R.face f))
          (xor (R.swapped f) s) := by
      rintro _ rfl
      rfl
    rw [← e₂ (K.side.symm (t, a)) (by rw [← hfs, Equiv.symm_apply_apply]),
      e₁ (K'.side.symm (R.tet t, R.perm t a)) (by rw [e, Equiv.symm_apply_apply])]
    simp only [n, hfs]
  refine (Finset.sum_congr rfl fun r _ => congrArg (_ * ·) (hterm r)).trans ?_
  rw [← (Equiv.piCongrLeft (fun f => Fin (S.faceRank K' c' f)) R.face).sum_comp]
  refine Eq.trans (b := ∑ i : ∀ f, Fin (S.faceRank K' c' (R.face f)),
      (∏ f, φ' (R.face f) (i f)) * ∏ t, m t fun a => W (K.side.symm (t, a)).1 (i _)
        (K.side.symm (t, a)).2) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · rw [← R.face.prod_comp]
    simp only [Equiv.piCongrLeft_apply_apply]
  have hpair : ∀ {l : K.Face → ℕ} (ψ : ∀ f, Fin (l f) → k) (V : ∀ f, Fin (l f) → Bool → S.Vec)
      (i : ∀ f, Fin (l f)), (∏ f, ψ f (i f)) *
        ∏ t, m t (fun a => V (K.side.symm (t, a)).1 (i _) (K.side.symm (t, a)).2) =
      ∏ t, m t fun a => bif (K.side.symm (t, a)).2 then V (K.side.symm (t, a)).1 (i _) true
        else ψ (K.side.symm (t, a)).1 (i _) • V (K.side.symm (t, a)).1 (i _) false := by
    intro l ψ V i
    have h₁ := MultilinearMap.sidesMap_apply K.side m
      (fun f => ψ f (i f) • V f (i f) false) fun f => V f (i f) true
    rw [MultilinearMap.map_smul_univ, smul_apply,
      MultilinearMap.sidesMap_apply] at h₁
    refine (Eq.trans ?_ h₁)
    refine congrArg _ (Finset.prod_congr rfl fun t _ => congrArg _ (funext fun a => ?_))
    rcases K.side.symm (t, a) with ⟨f, _ | _⟩ <;> rfl
  simp only [hpair, m]
  refine MultilinearMap.sum_prod_eq_of_tensor K.side _
    (fun f r => φ f r • S.faceVector K c f r false) (fun f r => S.faceVector K c f r true)
    (fun f r => φ' (R.face f) r • W f r false) (fun f r => W f r true) fun f => ?_
  simpa [TensorProduct.smul_tmul', W, n] using h f

open Classical in
/-- Relabelled states have the same contraction. -/
theorem gluingContraction_relabel (c : K.Edge → S.Colour) :
    S.gluingContraction K' (S.relabelColour R c) = S.gluingContraction K c := by
  simpa [gluingContraction] using S.sum_prod_symbol_relabel R c (fun _ _ => 1) (fun _ _ => 1)
    fun f => by simpa using S.copairing_relabel R c f

open Classical in
/-- Relabelled gluings with corresponding colours and weights have the same value with factors
at the faces that correspond. -/
theorem gluingValueWith_relabel (Sys : K.Edge → Finset S.Colour) (Sys' : K'.Edge → Finset S.Colour)
    (hSys : ∀ e, Sys' (R.edge e) =
      bif R.reversed e then (Sys e).image S.flip else Sys e)
    (wt : K.Edge → S.Colour → k) (wt' : K'.Edge → S.Colour → k)
    (hwt : ∀ e, ∀ x ∈ Sys e,
      wt' (R.edge e) (bif R.reversed e then S.flip x else x) = wt e x)
    (cond : (c : K.Edge → S.Colour) → (∀ f, Fin (S.faceRank K c f)) → k)
    (cond' : (c : K'.Edge → S.Colour) → (∀ f, Fin (S.faceRank K' c f)) → k)
    (h : ∀ c : K.Edge → S.Colour,
      ∑ r, cond' (S.relabelColour R c) r * ∏ t, S.symbol (S.tetColour K' (S.relabelColour R c) t)
          (fun a => S.faceVector K' (S.relabelColour R c) _ (r (K'.side.symm (t, a)).1)
            (K'.side.symm (t, a)).2) =
        ∑ r, cond c r * ∏ t, S.symbol (S.tetColour K c t) fun a =>
          S.faceVector K c _ (r (K.side.symm (t, a)).1) (K.side.symm (t, a)).2) :
    S.gluingValueWith K' Sys' wt' cond' = S.gluingValueWith K Sys wt cond := by
  refine (Finset.sum_bij (fun c _ => S.relabelColour R c) (fun c hc => ?_)
    (fun c₁ _ c₂ _ e => funext fun i => ?_) (fun c' hc' => ?_) fun c hc => ?_).symm
  · refine Fintype.mem_piFinset.2 fun e' => ?_
    obtain ⟨e, rfl⟩ := R.edge.surjective e'
    have := Fintype.mem_piFinset.1 hc e
    rw [hSys, relabelColour_edge]
    cases R.reversed e
    · exact this
    · exact Finset.mem_image_of_mem _ this
  · have e₁ := congrFun e (R.edge i)
    rw [relabelColour_edge, relabelColour_edge] at e₁
    cases hi : R.reversed i <;> simp only [hi, cond_false, cond_true] at e₁
    · exact e₁
    · exact S.flip_flip.injective e₁
  · refine ⟨fun e => bif R.reversed e then S.flip (c' (R.edge e)) else c' (R.edge e),
      Fintype.mem_piFinset.2 fun e => ?_, funext fun e' => ?_⟩
    · have := Fintype.mem_piFinset.1 hc' (R.edge e)
      rw [hSys] at this
      cases hi : R.reversed e <;> simp only [hi, cond_false, cond_true] at this ⊢
      · exact this
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 this
        rwa [← hxe, S.flip_flip]
    · obtain ⟨e, rfl⟩ := R.edge.surjective e'
      cases hi : R.reversed e <;> simp [relabelColour_edge, hi, S.flip_flip _]
  · rw [h c, ← R.edge.prod_comp]
    refine congrArg (· * _) (Finset.prod_congr rfl fun e _ => ?_)
    rw [relabelColour_edge, hwt e _ (Fintype.mem_piFinset.1 hc e)]

open Classical in
/-- Relabelled gluings with corresponding colours and weights have the same value. -/
theorem gluingValue_relabel (Sys : K.Edge → Finset S.Colour) (Sys' : K'.Edge → Finset S.Colour)
    (hSys : ∀ e, Sys' (R.edge e) =
      bif R.reversed e then (Sys e).image S.flip else Sys e)
    (wt : K.Edge → S.Colour → k) (wt' : K'.Edge → S.Colour → k)
    (hwt : ∀ e, ∀ x ∈ Sys e,
      wt' (R.edge e) (bif R.reversed e then S.flip x else x) = wt e x) :
    S.gluingValue K' Sys' wt' = S.gluingValue K Sys wt := by
  rw [← gluingValueWith_one, ← gluingValueWith_one]
  refine S.gluingValueWith_relabel R Sys Sys' hSys wt wt' hwt _ _ fun c => ?_
  simpa [gluingContraction] using S.gluingContraction_relabel R c

end SixJSystem

end RelativeModular
