/-
The images respect the relations at a wall.
-/
import Canon.Lemmas.SLnSkein.CornerVertex
import Canon.Lemmas.Skein.SLnCounit.WallEntries
import Canon.Lemmas.Skein.SLnCut.WallRelations
import Canon.Lemmas.Skein.SLnTriangle.WallSetting

/-!
# The relations at a wall

In each relation at a wall the entries of one web are those of the other composed with a vertex, a
turn or a crossing, and these are flippable and move across both corners, so the images satisfy the
relation.

## Main results

* `Skein.SLnTriangle.eq_sum_vertexNearWall`, `Skein.SLnTriangle.eq_smul_capAtWall`,
  `Skein.SLnTriangle.eq_sum_capNearWall`, `Skein.SLnTriangle.eq_add_crossingAtWall`: the images of
  the webs of the four relations.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set SLnSkein SLnSkein.VectorCat Skein.WebPicture
open Skein.SLnCounit (sum_vertexOut_smul)

noncomputable section

universe w

namespace Skein.SLnTriangle

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ} {B : Type w} [Ring B] [Algebra R B]
  {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R} {T T' : Bool → Fin n → Fin n → B}

/-- A sum against a positive crossing, in a module. -/
theorem sum_rPos_smul {N : Type*} [AddCommMonoid N] [Module R N] (a b : Fin n)
    (F : Fin n × Fin n → N) :
    ∑ p, rPos v p.1 p.2 a b • F p = posSwap v a b • F (b, a) + posStay v a b • F (a, b) := by
  refine (Finset.sum_congr rfl fun p _ => by rw [rPos_comm]).trans
    (b := ∑ p : Fin n × Fin n, rPos v a b p.1 p.2 • F p) ?_
  simp [rPos, add_smul, Finset.sum_add_distrib, ite_and, ite_smul, Fintype.sum_prod_type]

/-- A sum against a turn with its ends on the left, in a module. -/
theorem sum_capMat_smul {N : Type*} [AddCommMonoid N] [Module R N] (F : Fin n × Fin n → N) :
    (∑ p : Fin n × Fin n, capMat (R := R) v p PUnit.unit • F p) =
      ∑ k : Fin n, (((wallConst v (Fin.rev k))⁻¹ : Rˣ) : R) • F (k, k.rev) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k.rev (fun d _ hd => by
    rw [capMat, if_neg fun e' => hd (Fin.rev_eq_iff.1 e'.symm), zero_smul]) (by simp)]
  rw [capMat, if_pos (Fin.rev_rev k).symm]

/-- The entries of a turn with its ends on the right. -/
theorem cupMat_apply (i j : Fin n) : cupMat (R := R) v PUnit.unit (i, j) =
    if i = j.rev then (wallConst v i : R) else 0 := by
  rw [cupMat]
  exact if_congr (by rw [eq_comm, Fin.rev_eq_iff]) rfl rfl

/-- The parts inside and outside of a union. -/
theorem inter_sdiff_of_union {α : Type*} {X O E D : Set α} (h : X = O ∪ E) (hO : Disjoint O D)
    (hE : E ⊆ D) : X ∩ D = E ∧ X \ D = O := by
  rw [h, union_inter_distrib_right, hO.inter_eq, empty_union, inter_eq_left.2 hE,
    union_sdiff_distrib, hO.sdiff_eq_left, sdiff_eq_empty.2 hE, union_empty]
  exact ⟨rfl, rfl⟩

/-- The states of two consecutive ends. -/
theorem endStates_pair (e : Fin 2 → EuclideanHalfSpace 2 × ℝ) (b b' : Bool) (i j k : Fin n) :
    endStates (R := R) (v := v) (Word.tensor (.gen (e 0, b)) (.gen (e 1, b'))) (i, j) k =
      {q | ∃ t, ![i, j] t = k ∧ q = e t} := by
  ext q
  refine ⟨?_, ?_⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    exacts [⟨0, h'.symm, h⟩, ⟨1, h'.symm, h⟩]
  · rintro ⟨t, rfl, rfl⟩
    fin_cases t
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]

variable {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} {f : ℝ → ℝ}

/-- The states of the pictures at the wall. -/
theorem image_wallStates {m : ℕ} (s : Fin m → Fin n) (k : Fin n) :
    Prod.map ψ f '' (wallStates s k ∩ standardHalfBall) =
      {q | ∃ i, s i = k ∧ q = Prod.map ψ f (wallPoint (strandPos m i))} := by
  ext q
  constructor
  · rintro ⟨r, ⟨⟨i, hi, rfl⟩, -⟩, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨⟨i, hi, rfl⟩, wallPoint_mem_standardHalfBall i⟩, rfl⟩

/-- Webs with one picture inside and agreeing outside have the same framed points and vertices. -/
theorem frames_eq_of_hasPicture {φ : EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × ℝ}
    {D : Set (EuclideanHalfSpace 2 × ℝ)} {P P' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {A : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : Set (EuclideanHalfSpace 2 × ℝ)} {Ts Ts' : Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (h : P.HasPicture φ D A V Ts) (h' : P'.HasPicture φ D A V Ts')
    (hag : FramedWeb.AgreeOutside (φ '' D) P' P) :
    P'.frames = P.frames ∧ P'.vertices = P.vertices := by
  constructor
  · rw [← inter_union_sdiff P'.frames (pairsOver (φ '' D)), h'.1, hag.1, ← h.1, inter_union_sdiff]
  · rw [← inter_union_sdiff P'.vertices (φ '' D), h'.2.1, hag.2.1, ← h.2.1, inter_union_sdiff]

/-- **The webs of a move at the wall stated anew form a move.** -/
theorem isWallMove_restate {κ : Type*} {P W : κ → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {A : κ → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : κ → Set (EuclideanHalfSpace 2 × ℝ)} {Ts Ts' : κ → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (hψ : IsOrientedHalfDisc halfPlaneOrientation ψ) (hf : IsHeightChange f)
    (hpic : ∀ i, (P i).HasPicture (Prod.map ψ f) standardHalfBall (A i) (V i) (Ts i))
    (hag : ∀ i j, FramedWeb.AgreeOutside (Prod.map ψ f '' standardHalfBall) (P i) (P j))
    (hno : ∀ i, NoEndBetween (𝓡∂ 2) ((P i).carrier \ Prod.map ψ f '' standardHalfBall) (ψ 0)
      {(ψ 0, f (-1))} {(ψ 0, f 1)})
    {Out : Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (hW : ∀ i, (W i).frames = (P i).frames ∧ (W i).vertices = (P i).vertices)
    (hWs : ∀ i k, (W i).states k ∩ Prod.map ψ f '' standardHalfBall =
        Prod.map ψ f '' (Ts' i k ∩ standardHalfBall) ∧
      (W i).states k \ Prod.map ψ f '' standardHalfBall = Out k) :
    FramedWeb.IsWallMove halfPlaneOrientation W A V Ts' := by
  refine ⟨ψ, f, hψ, hf, fun i => ⟨?_, ?_, fun k => (hWs i k).1⟩, fun i j => ⟨?_, ?_, fun k => ?_⟩,
    fun i => ?_⟩
  · rw [(hW i).1]; exact (hpic i).1
  · rw [(hW i).2]; exact (hpic i).2.1
  · rw [(hW i).1, (hW j).1]; exact (hag i j).1
  · rw [(hW i).2, (hW j).2]; exact (hag i j).2.1
  · rw [(hWs i k).2, (hWs j k).2]
  · simpa only [FramedWeb.carrier, (hW i).1] using hno i

/-- **A local image as a sum over the states at the ends.** -/
theorem IsLocalImage.exists_eq_sum {D : Set (EuclideanHalfSpace 2 × ℝ)}
    {P₀ P₁ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {u₀ u₁ : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    {g : (⟨u₁.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨u₀.map Prod.snd⟩}
    (h : IsLocalImage ε T T' D P₀ P₁ g) (hε : IsEvaluation ε) (hb₁ : IsBanded P₁)
    (hag : FramedWeb.AgreeOutside D P₀ P₁) (hl₁ : ListsEndsIn P₁ D u₁)
    {q : ((vectorBraiding (R := R) n v).val (u₀.map Prod.snd)).ι}
    (hq : ∀ k, P₀.states k ∩ D = endStates u₀ q k) {X₀ : B}
    (hX₀ : IsTriangleImage ε T T' P₀ X₀) :
    ∃ X : ((vectorBraiding (R := R) n v).val (u₁.map Prod.snd)).ι → B,
      X₀ = ∑ p, mat g p q • X p ∧ ∀ p (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) (Y : B),
        W.frames = P₁.frames ∧ W.vertices = P₁.vertices →
        (∀ k, W.states k ∩ D = endStates u₁ p k) → FramedWeb.AgreeOutside D W P₀ →
        IsTriangleImage ε T T' W Y → X p = Y := by
  choose W hWf hWv hWs using fun p => exists_restate_local (R := R) (v := v) hl₁
    (Out := fun k => P₀.states k \ D) (fun k => (hag.2.2 k).symm) p
  choose X hX using fun p => exists_isTriangleImage (T := T) (T' := T') hε
    (hb₁.of_frames_eq (hWf p))
  refine ⟨X, h _ q (fun k => disjoint_sdiff_left) (fun k => ?_) X₀ hX₀ W
    (fun p => ⟨hWf p, hWv p, hWs p⟩) X hX, fun p W' Y hW' hs' hag' hY => ?_⟩
  · rw [← hq, sdiff_union_inter]
  · have hWW : W' = W p := FramedWeb.ext (hW'.1.trans (hWf p).symm) (hW'.2.trans (hWv p).symm)
      (funext fun k => by rw [hWs, ← hag'.2.2 k, ← hs' k, sdiff_union_inter])
    exact (hX p).unique (hWW ▸ hY)

/-- **A vertex near the wall.** -/
theorem eq_sum_vertexNearWall (hε : IsEvaluation ε) {b : Bool}
    (hT : QuantumGroup.IsQMatrix (qParam n v)⁻¹ (T !b) ∧
      QuantumGroup.qdet (qParam n v)⁻¹ (T !b) = 1)
    (hT' : QuantumGroup.IsQMatrix (qParam n v)⁻¹ (T' !b) ∧
      QuantumGroup.qdet (qParam n v)⁻¹ (T' !b) = 1)
    {W₀ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {W : Equiv.Perm (Fin n) → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (hM : IsBandedWallMove (fun i : Option (Equiv.Perm (Fin n)) => i.elim W₀ W)
      (fun i => i.elim (vertexNearWall n b) fun _ => WebPicture.wallStrands n b)
      (fun i => i.elim {(halfPoint 1 0, 0)} fun _ => ∅)
      (fun i => i.elim (fun _ => ∅) fun σ => wallStates fun k => σ (Fin.rev k)))
    (hb₀ : IsBanded W₀) (hb : ∀ σ, IsBanded (W σ)) {X₀ : B} {X : Equiv.Perm (Fin n) → B}
    (hX₀ : IsTriangleImage ε T T' W₀ X₀) (hX : ∀ σ, IsTriangleImage ε T T' (W σ) (X σ)) :
    X₀ = ∑ σ : Equiv.Perm (Fin n), ((((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) *
      (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ) • X σ := by
  obtain ⟨ψ, f, t₀, hψ, hf, hpic, hag, hno, hband, hheight⟩ := hM
  obtain ⟨u, h, hl, hs⟩ := exists_endWord_genPow (R := R) (n := n) (v := v) b
    fun i : Fin n => Prod.map ψ f (wallPoint (strandPos n i))
  obtain ⟨g, hgf, hge, hgm⟩ := exists_castMorphism (B := B) h
    ((↑(∏ i : Fin n, wallConst v i)⁻¹ : R) • vertexInHom v b)
  have hg : ∀ p, mat g p PUnit.unit = vertexOut v (powStates v b n (stateCast n R v h p)) :=
    fun p => by
    rw [hgm]
    show (↑(∏ i : Fin n, wallConst v i)⁻¹ : R) * vertexIn v _ = _
    rw [vertexIn, ← Units.coe_prod, Units.inv_mul_cancel_left]
  have hpic₁ : (W 1).HasPicture (Prod.map ψ f) standardHalfBall (WebPicture.wallStrands n b) ∅
      (wallStates fun k => (1 : Equiv.Perm (Fin n)) (Fin.rev k)) := hpic (some 1)
  have hl₀ : ListsEndsIn W₀ (Prod.map ψ f '' standardHalfBall) .unit :=
    listsEndsIn_vertexNearWall hψ hf (hpic none) rfl
  have hl₁ : ListsEndsIn (W 1) (Prod.map ψ f '' standardHalfBall) u :=
    listsEndsIn_wallStrands hψ hf hpic₁ hl
  let E : ((vectorBraiding (R := R) n v).val (u.map Prod.snd)).ι ≃ (Fin n → Fin n) :=
    (stateCast n R v h).trans (powStates v b n)
  have hstates : ∀ (w : Fin n → Fin n) k, endStates u (E.symm w) k =
      Prod.map ψ f '' (wallStates w k ∩ standardHalfBall) := fun w k => by
    rw [hs, image_wallStates]
    show {q | ∃ i, E (E.symm w) i = k ∧ _} = _
    rw [E.apply_symm_apply]
  have hfr : ∀ σ, (W σ).frames = (W 1).frames ∧ (W σ).vertices = (W 1).vertices := fun σ =>
    frames_eq_of_hasPicture hpic₁ (hpic (some σ)) (hag (some σ) (some 1))
  have hrel : IsLocalRelation ε (Prod.map ψ f '' standardHalfBall) W₀ (W 1)
      (u₀ := .unit) (u₁ := u) g := by
    intro W₀' Out q W' hOut hf₀ hv₀ hs₀ hW'
    have hmove : FramedWeb.IsWallMove halfPlaneOrientation
        (fun i : Option (Equiv.Perm (Fin n)) =>
          i.elim W₀' fun σ => W' (E.symm fun k => σ (Fin.rev k)))
        (fun i => i.elim (vertexNearWall n b) fun _ => WebPicture.wallStrands n b)
        (fun i => i.elim {(halfPoint 1 0, 0)} fun _ => ∅)
        (fun i => i.elim (fun _ => ∅) fun σ => wallStates fun k => σ (Fin.rev k)) := by
      refine isWallMove_restate hψ hf hpic hag hno (Out := Out) ?_ ?_
      · rintro (_ | σ)
        · exact ⟨hf₀, hv₀⟩
        · exact ⟨(hW' _).1.trans (hfr σ).1.symm, (hW' _).2.1.trans (hfr σ).2.symm⟩
      · rintro (_ | σ) k
        · refine inter_sdiff_of_union ((hs₀ k).trans ?_) (hOut k) (image_mono inter_subset_right)
          show Out k ∪ ∅ = Out k ∪ _
          rw [Option.elim_none, empty_inter, image_empty]
        · exact inter_sdiff_of_union (((hW' _).2.2 k).trans (congrArg _ (hstates _ k))) (hOut k)
            (image_mono inter_subset_right)
    rw [StatedSLnSkein.mk_vertexNearWall hmove, map_sum]
    refine Eq.trans ?_ (E.symm.sum_comp fun p =>
      mat g p q * ε (StatedSLnSkein.mk halfPlaneOrientation R v (W' p)))
    refine (Finset.sum_congr rfl fun σ _ => (map_smul ε _ _).trans ?_).trans
      ((sum_vertexOut_smul (v := v) fun w =>
        ε (StatedSLnSkein.mk halfPlaneOrientation R v (W' (E.symm w)))).symm.trans
          (Finset.sum_congr rfl fun w _ => ?_))
    · rfl
    · show vertexOut v w • _ = mat g (E.symm w) PUnit.unit * _
      rw [hg, smul_eq_mul]
      show _ = vertexOut v (E (E.symm w)) * _
      rw [E.apply_symm_apply]
  have himg := eq_sum_of_bandedWallMove (T := T) (T' := T') hε hψ hf (hag none (some 1)) (hno none)
    (hno (some 1)) hband hheight hb₀ (hb 1) hl₀ hl₁ (d₀ := (Fin.elim0 : Fin 0 → Bool)) rfl hl g
    (hgf ((isFlippable_vertexInHom v b).smul _))
    (hge _ ((isEquivariant_vertexInMat (T := fun x => T !x) hT.1 hT.2).smul _))
    (hge _ ((isEquivariant_vertexInMat (T := fun x => T' !x) hT'.1 hT'.2).smul _)) hrel
  obtain ⟨Y, hY, hYX⟩ := himg.exists_eq_sum hε (hb 1) (hag none (some 1)) hl₁ (q := PUnit.unit)
    (fun k => ((hpic none).2.2 k).trans (show Prod.map ψ f '' (∅ ∩ standardHalfBall) = ∅ by
      rw [empty_inter, image_empty])) hX₀
  rw [hY, ← E.symm.sum_comp]
  refine (Finset.sum_congr rfl fun w _ => ?_).trans
    ((sum_vertexOut_smul fun w => Y (E.symm w)).trans (Finset.sum_congr rfl fun σ _ =>
      congrArg _ ?_))
  · rw [hg]
    show vertexOut v (E (E.symm w)) • _ = vertexOut v w • Y (E.symm w)
    rw [E.apply_symm_apply]
  · exact hYX _ (W σ) (X σ) (hfr σ)
      (fun k => ((hpic (some σ)).2.2 k).trans (hstates _ k).symm) (hag (some σ) none) (hX σ)

/-- **A trivial arc at the wall.** -/
theorem eq_smul_capAtWall (hε : IsEvaluation ε) {b : Bool} {i j : Fin n}
    (hT : IsCorner v fun x => T !x) (hT' : IsCorner v fun x => T' !x)
    {W : Fin 2 → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (hM : IsBandedWallMove W ![capAtWall b, ∅] (fun _ => ∅) ![wallStates ![i, j], fun _ => ∅])
    (hb : ∀ k, IsBanded (W k)) {X : Fin 2 → B} (hX : ∀ k, IsTriangleImage ε T T' (W k) (X k)) :
    X 0 = (if i = Fin.rev j then (wallConst v i : R) else 0) • X 1 := by
  obtain ⟨ψ, f, t₀, hψ, hf, hpic, hag, hno, hband, hheight⟩ := hM
  let e : Fin 2 → EuclideanHalfSpace 2 × ℝ :=
    fun t => Prod.map ψ f (wallPoint (strandPos 2 t))
  let u : Word ((EuclideanHalfSpace 2 × ℝ) × Bool) := .tensor (.gen (e 0, b)) (.gen (e 1, !b))
  have hl₀ : ListsEndsIn (W 0) (Prod.map ψ f '' standardHalfBall) u :=
    listsEndsIn_capAtWall hψ hf (hpic 0) rfl
  have hl₁ : ListsEndsIn (W 1) (Prod.map ψ f '' standardHalfBall) .unit :=
    listsEndsIn_empty hψ hf (hpic 1) rfl
  have hstates : ∀ (i j k : Fin n), endStates (R := R) (v := v) u (i, j) k =
      Prod.map ψ f '' (wallStates ![i, j] k ∩ standardHalfBall) := fun i j k => by
    rw [image_wallStates]
    exact endStates_pair e b (!b) i j k
  have hrel : IsLocalRelation ε (Prod.map ψ f '' standardHalfBall) (W 0) (W 1)
      (u₀ := u) (u₁ := .unit) (cup (R := R) (n := n) v b) := by
    intro W₀' Out q W' hOut hf₀ hv₀ hs₀ hW'
    obtain ⟨i', j'⟩ := q
    have hmove : FramedWeb.IsWallMove halfPlaneOrientation ![W₀', W' PUnit.unit]
        ![capAtWall b, ∅] (fun _ => ∅) ![wallStates ![i', j'], fun _ => ∅] := by
      refine isWallMove_restate hψ hf hpic hag hno (Out := Out) ?_ ?_
      · intro t
        fin_cases t
        exacts [⟨hf₀, hv₀⟩, ⟨(hW' _).1, (hW' _).2.1⟩]
      · intro t k
        fin_cases t
        · exact inter_sdiff_of_union ((hs₀ k).trans (congrArg _ (hstates i' j' k))) (hOut k)
            (image_mono inter_subset_right)
        · refine inter_sdiff_of_union (((hW' PUnit.unit).2.2 k).trans ?_) (hOut k)
            (image_mono inter_subset_right)
          show Out k ∪ ∅ = Out k ∪ Prod.map ψ f '' (∅ ∩ standardHalfBall)
          rw [empty_inter, image_empty]
    have h := congrArg ε (StatedSLnSkein.mk_capAtWall hmove)
    rw [map_smul, smul_eq_mul] at h
    refine h.trans (Eq.trans ?_ (RMat.sum_unitObj _).symm)
    exact congrArg (· * _) (cupMat_apply i' j').symm
  have himg := eq_sum_of_bandedWallMove (T := T) (T' := T') hε hψ hf (hag 0 1) (hno 0) (hno 1)
    hband hheight (hb 0) (hb 1) hl₀ hl₁ (d₀ := ![b, !b]) rfl
    (d₁ := (Fin.elim0 : Fin 0 → Bool)) rfl
    (cup (R := R) (n := n) v b) (isFlippable_cup b) (hT.isEquivariant_cupMat b)
    (hT'.isEquivariant_cupMat b) hrel
  obtain ⟨Y, hY, hYX⟩ := himg.exists_eq_sum hε (hb 1) (hag 0 1) hl₁ (q := (i, j))
    (fun k => ((hpic 0).2.2 k).trans (hstates i j k).symm) (hX 0)
  rw [hY]
  refine (RMat.sum_unitObj _).trans (congrArg₂ (· • ·) ?_ ?_)
  · exact cupMat_apply i j
  · refine hYX _ (W 1) (X 1) ⟨rfl, rfl⟩ (fun k => ((hpic 1).2.2 k).trans ?_) (hag 1 0) (hX 1)
    show Prod.map ψ f '' (∅ ∩ standardHalfBall) = ∅
    rw [empty_inter, image_empty]

/-- **An arc turning back in front of the wall.** -/
theorem eq_sum_capNearWall (hε : IsEvaluation ε) (hn : 0 < n) {b : Bool}
    (hT : IsCorner v fun x => T !x) (hT' : IsCorner v fun x => T' !x)
    {W₀ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {W : Fin n → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (hM : IsBandedWallMove (fun i : Option (Fin n) => i.elim W₀ W)
      (fun i => i.elim (capNearWall b) fun _ => twoAtWall (!b) b) (fun _ => ∅)
      (fun i => i.elim (fun _ => ∅) fun k => wallStates ![k, Fin.rev k]))
    (hb₀ : IsBanded W₀) (hb : ∀ k, IsBanded (W k)) {X₀ : B} {X : Fin n → B}
    (hX₀ : IsTriangleImage ε T T' W₀ X₀) (hX : ∀ k, IsTriangleImage ε T T' (W k) (X k)) :
    X₀ = ∑ k : Fin n, (((wallConst v (Fin.rev k))⁻¹ : Rˣ) : R) • X k := by
  obtain ⟨ψ, f, t₀, hψ, hf, hpic, hag, hno, hband, hheight⟩ := hM
  let k₀ : Fin n := ⟨0, hn⟩
  let e : Fin 2 → EuclideanHalfSpace 2 × ℝ :=
    fun t => Prod.map ψ f (wallPoint (strandPos 2 t))
  let u : Word ((EuclideanHalfSpace 2 × ℝ) × Bool) := .tensor (.gen (e 0, !b)) (.gen (e 1, b))
  have hl₀ : ListsEndsIn W₀ (Prod.map ψ f '' standardHalfBall) .unit :=
    listsEndsIn_capNearWall hψ hf (hpic none) rfl
  have hl₁ : ListsEndsIn (W k₀) (Prod.map ψ f '' standardHalfBall) u :=
    listsEndsIn_twoAtWall hψ hf (hpic (some k₀)) rfl
  have hstates : ∀ (i j k : Fin n), endStates (R := R) (v := v) u (i, j) k =
      Prod.map ψ f '' (wallStates ![i, j] k ∩ standardHalfBall) := fun i j k => by
    rw [image_wallStates]
    exact endStates_pair e (!b) b i j k
  have hfr : ∀ k, (W k).frames = (W k₀).frames ∧ (W k).vertices = (W k₀).vertices := fun k =>
    frames_eq_of_hasPicture (hpic (some k₀)) (hpic (some k)) (hag (some k) (some k₀))
  have hrel : IsLocalRelation ε (Prod.map ψ f '' standardHalfBall) W₀ (W k₀)
      (u₀ := .unit) (u₁ := u) (cap (R := R) (n := n) v b) := by
    intro W₀' Out q W' hOut hf₀ hv₀ hs₀ hW'
    have hmove : FramedWeb.IsWallMove halfPlaneOrientation
        (fun i : Option (Fin n) => i.elim W₀' fun k => W' (k, k.rev))
        (fun i => i.elim (capNearWall b) fun _ => twoAtWall (!b) b) (fun _ => ∅)
        (fun i => i.elim (fun _ => ∅) fun k => wallStates ![k, Fin.rev k]) := by
      refine isWallMove_restate hψ hf hpic hag hno (Out := Out) ?_ ?_
      · rintro (_ | k)
        · exact ⟨hf₀, hv₀⟩
        · exact ⟨(hW' _).1.trans (hfr k).1.symm, (hW' _).2.1.trans (hfr k).2.symm⟩
      · rintro (_ | i) k
        · refine inter_sdiff_of_union ((hs₀ k).trans ?_) (hOut k) (image_mono inter_subset_right)
          show Out k ∪ ∅ = Out k ∪ _
          rw [Option.elim_none, empty_inter, image_empty]
        · exact inter_sdiff_of_union (((hW' _).2.2 k).trans (congrArg _ (hstates i _ k)))
            (hOut k) (image_mono inter_subset_right)
    rw [StatedSLnSkein.mk_capNearWall hmove, map_sum]
    simp only [map_smul]
    exact (sum_capMat_smul fun p => ε (StatedSLnSkein.mk halfPlaneOrientation R v (W' p))).symm
  have himg := eq_sum_of_bandedWallMove (T := T) (T' := T') hε hψ hf (hag none (some k₀))
    (hno none) (hno (some k₀)) hband hheight hb₀ (hb k₀) hl₀ hl₁
    (d₀ := (Fin.elim0 : Fin 0 → Bool)) rfl (d₁ := ![!b, b]) rfl
    (cap (R := R) (n := n) v b) (isFlippable_cap b) (hT.isEquivariant_capMat b)
    (hT'.isEquivariant_capMat b) hrel
  obtain ⟨Y, hY, hYX⟩ := himg.exists_eq_sum hε (hb k₀) (hag none (some k₀)) hl₁ (q := PUnit.unit)
    (fun k => ((hpic none).2.2 k).trans (show Prod.map ψ f '' (∅ ∩ standardHalfBall) = ∅ by
      rw [empty_inter, image_empty])) hX₀
  refine hY.trans ((sum_capMat_smul Y).trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_))
  exact hYX (k, k.rev) (W k) (X k) (hfr k)
    (fun l => ((hpic (some k)).2.2 l).trans (hstates k _ l).symm) (hag (some k) none) (hX k)

/-- **A crossing next to the wall.** -/
theorem eq_add_crossingAtWall (hε : IsEvaluation ε) {b : Bool} {i j : Fin n}
    (hT : IsCorner v fun x => T !x) (hT' : IsCorner v fun x => T' !x)
    {W : Fin 3 → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (hM : IsBandedWallMove W ![crossingAtWall b, twoAtWall b b, twoAtWall b b] (fun _ => ∅)
      ![wallStates ![i, j], wallStates ![i, j], wallStates ![j, i]])
    (hb : ∀ k, IsBanded (W k)) {X : Fin 3 → B} (hX : ∀ k, IsTriangleImage ε T T' (W k) (X k)) :
    X 0 = posStay v i j • X 1 + posSwap v i j • X 2 := by
  obtain ⟨ψ, f, t₀, hψ, hf, hpic, hag, hno, hband, hheight⟩ := hM
  let e : Fin 2 → EuclideanHalfSpace 2 × ℝ :=
    fun t => Prod.map ψ f (wallPoint (strandPos 2 t))
  let u : Word ((EuclideanHalfSpace 2 × ℝ) × Bool) := .tensor (.gen (e 0, b)) (.gen (e 1, b))
  have hl₀ : ListsEndsIn (W 0) (Prod.map ψ f '' standardHalfBall) u :=
    listsEndsIn_crossingAtWall hψ hf (hpic 0) rfl
  have hl₁ : ListsEndsIn (W 1) (Prod.map ψ f '' standardHalfBall) u :=
    listsEndsIn_twoAtWall hψ hf (hpic 1) rfl
  have hstates : ∀ (i j k : Fin n), endStates (R := R) (v := v) u (i, j) k =
      Prod.map ψ f '' (wallStates ![i, j] k ∩ standardHalfBall) := fun i j k => by
    rw [image_wallStates]
    exact endStates_pair e b b i j k
  have hfr : (W 2).frames = (W 1).frames ∧ (W 2).vertices = (W 1).vertices :=
    frames_eq_of_hasPicture (hpic 1) (hpic 2) (hag 2 1)
  let g : (⟨.tensor (.gen b) (.gen b)⟩ : VectorCat R n v) ⟶ ⟨.tensor (.gen b) (.gen b)⟩ :=
    (β_ (⟨.gen b⟩ : VectorCat R n v) ⟨.gen b⟩).hom
  have hg : ∀ p i j, mat g p (i, j) = rPos v p.1 p.2 i j := fun p i j =>
    congrFun (congrFun (crossing_same_hom (R := R) (n := n) v b) p) (i, j)
  have hrel : IsLocalRelation ε (Prod.map ψ f '' standardHalfBall) (W 0) (W 1)
      (u₀ := u) (u₁ := u) g := by
    intro W₀' Out q W' hOut hf₀ hv₀ hs₀ hW'
    obtain ⟨i', j'⟩ := q
    have hmove : FramedWeb.IsWallMove halfPlaneOrientation ![W₀', W' (i', j'), W' (j', i')]
        ![crossingAtWall b, twoAtWall b b, twoAtWall b b] (fun _ => ∅)
        ![wallStates ![i', j'], wallStates ![i', j'], wallStates ![j', i']] := by
      refine isWallMove_restate hψ hf hpic hag hno (Out := Out) ?_ ?_
      · intro t
        fin_cases t
        exacts [⟨hf₀, hv₀⟩, ⟨(hW' _).1, (hW' _).2.1⟩,
          ⟨(hW' _).1.trans hfr.1.symm, (hW' _).2.1.trans hfr.2.symm⟩]
      · intro t k
        fin_cases t
        exacts [inter_sdiff_of_union ((hs₀ k).trans (congrArg _ (hstates i' j' k))) (hOut k)
            (image_mono inter_subset_right),
          inter_sdiff_of_union (((hW' _).2.2 k).trans (congrArg _ (hstates i' j' k))) (hOut k)
            (image_mono inter_subset_right),
          inter_sdiff_of_union (((hW' _).2.2 k).trans (congrArg _ (hstates j' i' k))) (hOut k)
            (image_mono inter_subset_right)]
    have h := congrArg ε (StatedSLnSkein.mk_crossingAtWall hmove)
    rw [map_add, map_smul, map_smul] at h
    refine h.trans (Eq.trans ?_ (Finset.sum_congr rfl fun p _ =>
      congrArg (· • ε (StatedSLnSkein.mk halfPlaneOrientation R v (W' p))) (hg p i' j').symm))
    exact (add_comm _ _).trans
      (sum_rPos_smul i' j' fun p => ε (StatedSLnSkein.mk halfPlaneOrientation R v (W' p))).symm
  have himg := eq_sum_of_bandedWallMove (T := T) (T' := T') hε hψ hf (hag 0 1) (hno 0) (hno 1)
    hband hheight (hb 0) (hb 1) hl₀ hl₁ (d₀ := ![b, b]) rfl (d₁ := ![b, b]) rfl
    g (isFlippable_braiding b) (hT.isEquivariant_crossing b b)
    (hT'.isEquivariant_crossing b b) hrel
  obtain ⟨Y, hY, hYX⟩ := himg.exists_eq_sum hε (hb 1) (hag 0 1) hl₁ (q := (i, j))
    (fun k => ((hpic 0).2.2 k).trans (hstates i j k).symm) (hX 0)
  refine hY.trans (Eq.trans (Finset.sum_congr rfl fun p _ => congrArg (· • Y p) (hg p i j))
    ((sum_rPos_smul i j Y).trans ?_))
  exact (add_comm _ _).trans (congrArg₂ (· + ·)
    (congrArg _ (hYX (i, j) (W 1) (X 1) ⟨rfl, rfl⟩
      (fun k => ((hpic 1).2.2 k).trans (hstates i j k).symm) (hag 1 0) (hX 1)))
    (congrArg _ (hYX (j, i) (W 2) (X 2) hfr
      (fun k => ((hpic 2).2.2 k).trans (hstates j i k).symm) (hag 2 0) (hX 2))))

end Skein.SLnTriangle
