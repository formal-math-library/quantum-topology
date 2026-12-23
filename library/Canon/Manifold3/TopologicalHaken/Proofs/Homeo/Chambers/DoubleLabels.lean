/-
Labels of a manifold extended to its double.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.MirrorSets

/-!
# Labels of the double

Let an open set of a space be labelled by the vertices of a tree on which the group of the double
acts, the labels on the seam being fixed by their reflections.  The preimage in the double is
labelled: a path class is compared with the copy of its fold in the copy of its end, and the label
of the fold is moved by the difference, with the involution in the second copy.  The flip turns
into the involution.

## Main results

* `LowDimensionalTopology.Chambers.TreeFlip.exists_doubleLabelling`: the labels of the double.
-/

noncomputable section

open Set Topology
open Canon (Labelling)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

namespace Doubling

variable (D : Doubling X M) (a₀ : D.seam)

/-- The fold of a path class from the base point. -/
def foldPath {y : M} (p : Quotient (D.base a₀) y) : Quotient (a₀ : X) (D.fold y) :=
  (p.map D.fold).cast (D.fold_copy false a₀).symm rfl

/-- The fold of a loop at the base point. -/
def foldLoop (g : FundamentalGroup M (D.base a₀)) : FundamentalGroup X (a₀ : X) :=
  FundamentalGroup.fromPath ((g.toPath.map D.fold).cast (D.fold_copy false a₀).symm
    (D.fold_copy false a₀).symm)

/-- A loop put into a copy. -/
def copyLoop (b : Bool) (g : FundamentalGroup X (a₀ : X)) : FundamentalGroup M (D.base a₀) :=
  FundamentalGroup.fromPath ((g.toPath.map (D.copy b)).cast (D.copy_seam a₀.2 false b)
    (D.copy_seam a₀.2 false b))

/-- In the first copy it is the map of the copy. -/
theorem copyLoop_false (g : FundamentalGroup X (a₀ : X)) :
    D.copyLoop a₀ false g = FundamentalGroup.map (D.copy false) a₀ g := by
  unfold copyLoop
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- The flip carries a copy of a loop to the other. -/
theorem flipHom_copyLoop (b : Bool) (g : FundamentalGroup X (a₀ : X)) :
    D.flipHom a₀ (D.copyLoop a₀ b g) = D.copyLoop a₀ (!b) g := by
  refine congrArg FundamentalGroup.fromPath (a₁ := (D.flipHom a₀ (D.copyLoop a₀ b g)).toPath)
    (a₂ := ((g.toPath.map (D.copy (!b))).cast (D.copy_seam a₀.2 false (!b))
      (D.copy_seam a₀.2 false (!b)))) ?_
  rw [D.toPath_flipHom]
  show D.flipTo a₀ (a := a₀) ((g.toPath.map (D.copy b)).cast _ _) = _
  generalize g.toPath = q
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  simp only [flipTo, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg qmk (Path.ext (funext fun t => D.flip_copy b (q t)))

/-- The fold of a loop and a path. -/
theorem foldPath_trans_loop {y : M} (g : FundamentalGroup M (D.base a₀))
    (p : Quotient (D.base a₀) y) :
    D.foldPath a₀ (g.toPath.trans p) = (D.foldLoop a₀ g).toPath.trans (D.foldPath a₀ p) := by
  rw [foldPath, map_trans_quotient,
    trans_cast (D.fold_copy false a₀).symm (D.fold_copy false a₀).symm rfl]
  rfl

/-- The fold of a path and a path after it. -/
theorem foldPath_trans {y z : M} (p : Quotient (D.base a₀) y) (η : Path y z) :
    D.foldPath a₀ (p.trans (qmk η)) =
      (D.foldPath a₀ p).trans (qmk (η.map D.fold.continuous)) := by
  rw [foldPath, map_trans_quotient, trans_cast (D.fold_copy false a₀).symm rfl rfl,
    Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- A loop in front changes the defect by the loop and the copy of its fold. -/
theorem defect_trans_loop (b : Bool) {y : M} (hy : D.copy b (D.fold y) = y)
    (g : FundamentalGroup M (D.base a₀)) (p : Quotient (D.base a₀) y) :
    D.defect a₀ b hy (g.toPath.trans p) =
      (D.copyLoop a₀ b (D.foldLoop a₀ g))⁻¹ * D.defect a₀ b hy p * g := by
  show FundamentalGroup.fromPath ((g.toPath.trans p).trans
      ((((g.toPath.trans p).map D.fold).map (D.copy b)).cast (D.base_eq a₀ b) hy.symm).symm) =
    FundamentalGroup.fromPath (g.toPath.trans ((p.trans
      (((p.map D.fold).map (D.copy b)).cast (D.base_eq a₀ b) hy.symm).symm).trans
      (D.copyLoop a₀ b (D.foldLoop a₀ g)).toPath.symm))
  refine congrArg FundamentalGroup.fromPath ?_
  rw [map_trans_quotient, map_trans_quotient,
    trans_cast (D.base_eq a₀ b) (D.base_eq a₀ b) hy.symm]
  have h : ((g.toPath.map D.fold).map (D.copy b)).cast (D.base_eq a₀ b) (D.base_eq a₀ b) =
      (D.copyLoop a₀ b (D.foldLoop a₀ g)).toPath := by
    show _ = (((g.toPath.map D.fold).cast _ _).map (D.copy b)).cast _ _
    generalize g.toPath = q
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext rfl)
  rw [h]
  generalize (D.copyLoop a₀ b (D.foldLoop a₀ g)).toPath = A,
    ((p.map D.fold).map (D.copy b)).cast (D.base_eq a₀ b) hy.symm = B
  induction A using Path.Homotopic.Quotient.ind with | mk A => ?_
  induction B using Path.Homotopic.Quotient.ind with | mk B => ?_
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  generalize g.toPath = C
  induction C using Path.Homotopic.Quotient.ind with | mk C => ?_
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- On the seam the two defects differ by the crossing of the fold. -/
theorem defect_false_eq {x : D.seam} (h₀ : D.copy false (D.fold (D.copy false x)) = D.copy false x)
    (h₁ : D.copy true (D.fold (D.copy false x)) = D.copy false x)
    (p : Quotient (D.base a₀) (D.copy false x)) :
    D.defect a₀ false h₀ p =
      D.crossing a₀ (a := x)
          (((D.foldPath a₀ p).cast rfl (D.fold_copy false x).symm).map (D.copy false)) *
        D.defect a₀ true h₁ p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  let q₁ : Quotient (D.base a₀) (D.copy false x) :=
    (((qmk p).map D.fold).map (D.copy true)).cast (D.base_eq a₀ true) h₁.symm
  let q₀ : Quotient (D.base a₀) (D.copy false x) :=
    (((qmk p).map D.fold).map (D.copy false)).cast (D.base_eq a₀ false) h₀.symm
  have e₀ : ((D.foldPath a₀ (qmk p)).cast rfl (D.fold_copy false x).symm).map (D.copy false) =
      q₀ := by
    simp only [q₀, foldPath, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext rfl)
  have e₁ : D.flipTo a₀ (a := x) q₀ = q₁ := by
    simp only [q₀, q₁, flipTo, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t => D.flip_copy false _))
  rw [e₀]
  show FundamentalGroup.fromPath ((qmk p).trans q₀.symm) = FundamentalGroup.fromPath
    (((qmk p).trans q₁.symm).trans ((D.flipTo a₀ q₀).trans q₀.symm))
  rw [e₁, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc q₁.symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The defect of a flipped class is the flipped defect of the other copy. -/
theorem defect_flipPath (b : Bool) {y : M} (hy : D.copy b (D.fold y) = y)
    (hy' : D.copy (!b) (D.fold (D.flip y)) = D.flip y) (p : Quotient (D.base a₀) y) :
    D.defect a₀ (!b) hy' (D.flipPath a₀ p) = D.flipHom a₀ (D.defect a₀ b hy p) := by
  refine congrArg FundamentalGroup.fromPath (a₂ := (D.flipHom a₀ (D.defect a₀ b hy p)).toPath) ?_
  rw [D.toPath_flipHom]
  show _ = D.flipTo a₀ (a := a₀)
    (p.trans (((p.map D.fold).map (D.copy b)).cast (D.base_eq a₀ b) hy.symm).symm)
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [flipTo, flipPath, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  refine congrArg qmk (Path.ext (funext fun t => ?_))
  simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Path.symm_apply, Function.comp_apply]
  split_ifs
  · rfl
  · rw [D.flip_copy, D.fold_flip]

/-- The fold of a flipped class. -/
theorem foldPath_flipPath {y : M} (p : Quotient (D.base a₀) y) :
    D.foldPath a₀ (D.flipPath a₀ p) = (D.foldPath a₀ p).cast rfl (D.fold_flip y) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [foldPath, flipPath, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg qmk (Path.ext (funext fun t => D.fold_flip _))

end Doubling

namespace Chambers.TreeFlip

variable {D : Doubling X M} {a₀ : D.seam} {V : Type*}
  [MulAction (FundamentalGroup M (D.base a₀)) V] {T : SimpleGraph V} (φ : TreeFlip D a₀ T)

/-- The involution in the second copy. -/
def side (b : Bool) (v : V) : V := cond b (φ.map v) v

/-- It is twisted by the copies. -/
theorem side_smul (b : Bool) (g : FundamentalGroup X (a₀ : X)) (v : V) :
    φ.side b (D.copyLoop a₀ false g • v) = D.copyLoop a₀ b g • φ.side b v := by
  cases b
  · rfl
  · show φ.map _ = _ • φ.map v
    rw [φ.map_smul, D.flipHom_copyLoop]
    rfl

variable [MulAction (FundamentalGroup X (a₀ : X)) V] [T2Space M] [LocallyPathConnectedSpace X]

/-- **The labels of the double.**  They agree with the given ones in the first copy, and the flip
turns into the involution. -/
theorem exists_doubleLabelling
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hcopy : ∀ (g : FundamentalGroup X (a₀ : X)) (v : V),
      g • v = FundamentalGroup.map (D.copy false) a₀ g • v)
    {W : Set X} (hW : IsOpen W)
    (L : Labelling (fun (g : FundamentalGroup X (a₀ : X)) (v : V) => g • v) W)
    (hfix : ∀ x (hx : x ∈ W) (hs : x ∈ D.seam) p,
      φ.mirror (a := ⟨x, hs⟩) p (L.toFun x hx p) = L.toFun x hx p) :
    ∃ L' : Labelling (fun (g : FundamentalGroup M (D.base a₀)) (v : V) => g • v) (D.fold ⁻¹' W),
      (∀ x (hx : x ∈ W) (hy : D.copy false x ∈ D.fold ⁻¹' W) (p : Quotient (a₀ : X) x),
        L'.toFun (D.copy false x) hy (p.map (D.copy false)) = L.toFun x hx p) ∧
      ∀ y (hy : y ∈ D.fold ⁻¹' W) (hy' : D.flip y ∈ D.fold ⁻¹' W) p,
        L'.toFun (D.flip y) hy' (D.flipPath a₀ p) = φ.map (L'.toFun y hy p) := by
  classical
  have hsd : ∀ z, ∃ b, D.copy b (D.fold z) = z := fun z => by
    obtain ⟨b, x, rfl⟩ := D.exists_copy z
    exact ⟨b, congrArg _ (D.fold_copy b x)⟩
  let val : ∀ z, z ∈ D.fold ⁻¹' W → ∀ b, D.copy b (D.fold z) = z → Quotient (D.base a₀) z → V :=
    fun z hz b hb p => (D.defect a₀ b hb p)⁻¹ • φ.side b (L.toFun (D.fold z) hz (D.foldPath a₀ p))
  -- the copies agree on the seam
  have hval : ∀ z hz b b' hb hb' p, val z hz b hb p = val z hz b' hb' p := by
    intro z hz b b' hb hb' p
    wlog hbb : b = false ∧ b' = true generalizing b b'
    · cases b <;> cases b'
      exacts [rfl, absurd ⟨rfl, rfl⟩ hbb, (this false true hb' hb ⟨rfl, rfl⟩).symm, rfl]
    obtain ⟨rfl, rfl⟩ := hbb
    obtain ⟨x, hx, rfl⟩ : z ∈ D.copy false '' D.seam :=
      ⟨_, (D.copy_eq_iff _).1 (hb.trans hb'.symm), hb⟩
    show (_ : FundamentalGroup M (D.base a₀))⁻¹ • L.toFun _ hz _ = _ • φ.map _
    rw [D.defect_false_eq a₀ (x := ⟨x, hx⟩) hb hb', mul_inv_rev, mul_smul]
    congr 1
    have hxW : x ∈ W := by simpa [D.fold_copy] using hz
    have h := hfix x hxW hx ((D.foldPath a₀ p).cast rfl (D.fold_copy false x).symm)
    have hL : ∀ {x' : X} (e : x = x') (hx' : x' ∈ W) (q : Quotient (a₀ : X) x'),
        L.toFun x hxW (q.cast rfl e) = L.toFun x' hx' q := by
      rintro _ rfl hx' q
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    rw [hL (D.fold_copy false x).symm hz] at h
    rw [inv_smul_eq_iff]
    exact h.symm
  let q : ∀ z, z ∈ D.fold ⁻¹' W → Quotient (D.base a₀) z → V :=
    fun z hz p => val z hz (hsd z).choose (hsd z).choose_spec p
  have hloop : ∀ z hz (g : FundamentalGroup M (D.base a₀)) p,
      q z hz (g.toPath.trans p) = g⁻¹ • q z hz p := fun z hz g p => by
    simp only [q, val]
    rw [D.defect_trans_loop, D.foldPath_trans_loop, L.map_loop, hcopy,
      ← D.copyLoop_false, φ.side_smul, mul_inv_rev, mul_inv_rev, inv_inv, mul_smul, mul_smul]
    congr 2
    rw [← mul_smul]
    have : D.copyLoop a₀ (hsd z).choose (D.foldLoop a₀ g) *
        D.copyLoop a₀ (hsd z).choose (D.foldLoop a₀ g)⁻¹ = 1 := by
      unfold Doubling.copyLoop
      show FundamentalGroup.fromPath ((((D.foldLoop a₀ g).toPath.symm.map _).cast _ _).trans
        (((D.foldLoop a₀ g).toPath.map _).cast _ _)) = 1
      rw [map_symm_quotient, ← symm_cast, Path.Homotopic.Quotient.symm_trans]
      rfl
    rw [this, one_smul]
  have hstep : ∀ (b : Bool) {y z : M} (hy : y ∈ D.fold ⁻¹' W) (hz : z ∈ D.fold ⁻¹' W)
      (p : Quotient (D.base a₀) y) (η : Path y z),
      (∀ t, D.copy b (D.fold (η t)) = η t ∧ η t ∈ D.fold ⁻¹' W) →
      q z hz (p.trans (qmk η)) = q y hy p := fun b y z hy hz p η hη => by
    have hby : D.copy b (D.fold y) = y := by simpa using (hη 0).1
    have hbz : D.copy b (D.fold z) = z := by simpa using (hη 1).1
    simp only [q]
    rw [hval y hy _ b _ hby, hval z hz _ b _ hbz]
    simp only [val]
    rw [D.defect_trans a₀ b hby hbz p η fun t => (hη t).1, D.foldPath_trans,
      L.map_path _ _ hy hz _ (η.map D.fold.continuous) fun t => (hη t).2]
  refine ⟨Labelling.ofLocal q hloop fun z hz => ?_, fun x hx hy p => ?_, fun y hy hy' p => ?_⟩
  · obtain ⟨b, x, rfl⟩ := D.exists_copy z
    by_cases hx : x ∈ D.seam
    · rw [D.copy_seam hx b false] at hz ⊢
      obtain ⟨N, hN, hnull⟩ := hloc (D.copy false x)
      obtain ⟨O, hO, hON, hjoin⟩ := D.exists_nhds_joined hx
        (Filter.inter_mem hN ((hW.preimage D.fold.continuous).mem_nhds hz))
      refine ⟨O, hO, fun y w hy hw p η hη => ?_⟩
      obtain ⟨σ', hσ⟩ := hjoin (hsd y).choose (D.fold y)
        (by rw [(hsd y).choose_spec]; exact η.source ▸ (hη 0).1)
      obtain ⟨τ', hτ⟩ := hjoin (hsd w).choose (D.fold w)
        (by rw [(hsd w).choose_spec]; exact η.target ▸ (hη 1).1)
      let σ : Path y (D.copy false x) := σ'.cast (hsd y).choose_spec.symm rfl
      let τ : Path w (D.copy false x) := τ'.cast (hsd w).choose_spec.symm rfl
      have h0 : (qmk η).trans (qmk τ) = qmk σ := by
        rw [← Path.Homotopic.Quotient.mk_trans]
        have h1 := Path.Homotopic.Quotient.eq.2 (hnull _ ((η.trans τ).trans σ.symm) (by
          simp only [Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
          exact ⟨⟨fun t => (hON (hη t).1).1, fun t => (hτ t).1.1⟩, fun t => (hσ t).1.1⟩))
        have h2 := congrArg (fun r => r.trans (qmk σ)) h1
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.mk_refl,
          Path.Homotopic.Quotient.refl_trans] at h2
        rw [Path.Homotopic.Quotient.mk_trans]
        exact h2
      rw [← hstep (hsd w).choose hw hz _ τ fun t => ⟨(hτ t).2, (hτ t).1.2⟩,
        Path.Homotopic.Quotient.trans_assoc, h0,
        hstep (hsd y).choose hy hz p σ fun t => ⟨(hσ t).2, (hσ t).1.2⟩]
    · refine ⟨(range (D.copy (!b)))ᶜ, (D.isClosed_range_copy _).isOpen_compl.mem_nhds ?_,
        fun y w hy hw p η hη => hstep b hy hw p η fun t => ⟨?_, (hη t).2⟩⟩
      · rintro ⟨x', h⟩
        simpa using D.eq_of_copy_eq h.symm hx
      · obtain ⟨b', x', h⟩ := D.exists_copy (η t)
        by_cases hb : b' = b
        · rw [← h, D.fold_copy, hb]
        · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
          exact absurd ⟨x', h⟩ (hη t).1
  · show q _ hy _ = _
    have hb : D.copy false (D.fold (D.copy false x)) = D.copy false x := by rw [D.fold_copy]
    simp only [q]
    rw [hval _ hy _ false _ hb]
    have hd : D.defect a₀ false hb (p.map (D.copy false)) = 1 := by
      induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
      refine congrArg FundamentalGroup.fromPath (a₂ := Path.Homotopic.Quotient.refl _) ?_
      have hq : ((((qmk p).map (D.copy false)).map D.fold).map (D.copy false)).cast
          (D.base_eq a₀ false) hb.symm = (qmk p).map (D.copy false) := by
        simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
        exact congrArg qmk (Path.ext (funext fun t => congrArg _ (D.fold_copy false _)))
      show ((qmk p).map (D.copy false)).trans _ = _
      rw [hq, Path.Homotopic.Quotient.trans_symm]
    simp only [val]
    rw [hd, inv_one, one_smul]
    show L.toFun _ hy (D.foldPath a₀ (p.map (D.copy false))) = _
    have hp : (D.foldPath a₀ (p.map (D.copy false))).cast rfl (D.fold_copy false x).symm = p := by
      induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
      simp only [Doubling.foldPath, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg qmk (Path.ext (funext fun t => D.fold_copy false _))
    conv_rhs => rw [← hp]
    have hL : ∀ {x' : X} (e : x = x') (hx' : x' ∈ W) (r : Quotient (a₀ : X) x'),
        L.toFun x' hx' r = L.toFun x hx (r.cast rfl e) := by
      rintro _ rfl hx' r
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    exact hL (D.fold_copy false x).symm hy _
  · show q _ hy' _ = φ.map (q _ hy _)
    have hb' : D.copy (!(hsd y).choose) (D.fold (D.flip y)) = D.flip y := by
      rw [D.fold_flip, ← D.flip_copy, (hsd y).choose_spec]
    simp only [q]
    rw [hval _ hy' _ (!(hsd y).choose) _ hb']
    simp only [val]
    rw [D.defect_flipPath a₀ (hsd y).choose (hsd y).choose_spec hb', φ.map_smul, map_inv,
      D.foldPath_flipPath]
    congr 1
    have hL : ∀ {x' : X} (e : x' = D.fold y) (hx' : x' ∈ W),
        L.toFun x' hx' ((D.foldPath a₀ p).cast rfl e) = L.toFun _ hy (D.foldPath a₀ p) := by
      rintro _ rfl hx'
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    rw [hL (D.fold_flip y) hy']
    cases (hsd y).choose
    · rfl
    · exact (φ.map_map _).symm

end Chambers.TreeFlip

end LowDimensionalTopology

end
