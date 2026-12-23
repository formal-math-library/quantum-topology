import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Tree
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.NormalForm

/-!
# The fundamental group of a surface that is all core

Along a tree of cells the values of paths between sites are trivial, and every generator is the
value of a loop. So the fundamental group is the group of the corners, which is a surface group,
and the group of an orientable surface when the net is coherent.
-/

noncomputable section

open Set Filter Topology
open Path.Homotopic (Quotient)

namespace Canon.SurfaceCells

open Skein

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace SiteNet

variable {N : SiteNet V}

section Paths

variable (hK : N.K ⊆ N.S) {T : N.SideSet}
  {Φ : ∀ {a b : N.K}, Quotient a b → CellGroup T} (hΦ : IsPathCharacter Φ)
  (hsmall : ∀ z {a b : N.K} (p : Path a b), range p ⊆ coreNhd z →
    Φ (Path.Homotopic.Quotient.mk p) = passValue T (cellAt hK a) (cellAt hK b))
include hΦ hsmall

/-- The value of a path inside one cell. -/
lemma coreCharacter_cell {a : Fin N.n} {x y : N.K} (p : Path x y)
    (hp : ∀ t, (p t : V) ∈ N.cell a) :
    Φ (Path.Homotopic.Quotient.mk p) =
      passValue T (cellAt hK x) a * passValue T a (cellAt hK y) := by
  let X := {w : N.K // (w : V) ∈ N.cell a}
  let incl : C(X, N.K) := ⟨Subtype.val, continuous_subtype_val⟩
  let U : X → Set X := fun z => incl ⁻¹' coreNhd z.1
  have key : ∀ {u v : X} (P : Quotient u v),
      Φ (P.map incl) = passValue T (cellAt hK u.1) a * passValue T a (cellAt hK v.1) := by
    intro u v P
    refine IsPathCharacter.ext (Φ := fun {u v} P => Φ (P.map incl))
      (Ψ := fun {u v} _ => passValue T (cellAt hK u.1) a * passValue T a (cellAt hK v.1))
      (U := U) (fun z => (isOpen_coreNhd z.1).preimage incl.continuous)
      (fun z => mem_coreNhd_self z.1) ?_ ?_ ?_ P
    · intro u v w p q
      change Φ ((p.trans q).map incl) = _
      rw [show (p.trans q).map incl = (p.map incl).trans (q.map incl) by
        induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
        induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
          ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
          ← Path.Homotopic.Quotient.mk_trans, Path.map_trans]]
      exact hΦ _ _
    · intro u v w p q
      change passValue T (cellAt hK u.1) a * passValue T a (cellAt hK w.1) = _
      have h := passValue_mul T v.1.2 v.2 (mem_cellAt hK v.1) v.2
      rw [passValue_self] at h
      rw [mul_assoc, ← mul_assoc (passValue T a (cellAt hK v.1)), h, one_mul]
    intro z u v q hq
    show Φ ((Path.Homotopic.Quotient.mk q).map incl) = _
    rw [← Path.Homotopic.Quotient.mk_map,
      hsmall z.1 (q.map incl.continuous) (by rintro _ ⟨t, rfl⟩; exact hq ⟨t, rfl⟩)]
    have hu : u.1 ∈ coreNhd z.1 := hq ⟨0, q.source⟩
    have hv : v.1 ∈ coreNhd z.1 := hq ⟨1, q.target⟩
    exact (passValue_mul T z.1.2 (hu.1 _ (mem_cellAt hK u.1)) z.2
      (hv.1 _ (mem_cellAt hK v.1))).symm
  exact key (u := ⟨x, by simpa using hp 0⟩) (v := ⟨y, by simpa using hp 1⟩)
    (Path.Homotopic.Quotient.mk
      ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩, Subtype.ext p.source,
        Subtype.ext p.target⟩)

omit hΦ hsmall in
lemma cellAt_site {a : Fin N.n} (h : N.site a ∈ N.K) : cellAt hK ⟨_, h⟩ = a := by
  by_contra hne
  have h1 : ‖N.site a - N.site (cellAt hK ⟨_, h⟩)‖ ≤ ‖N.site a - N.site a‖ :=
    (mem_cellAt hK ⟨_, h⟩).2.2 a
  rw [sub_self, norm_zero] at h1
  linarith [N.sep _ _ (Ne.symm hne)]

/-- Some path between the sites of adjacent cells has the value of that step. -/
lemma exists_path_step (hS : N.S ⊆ N.K) {a b : Fin N.n} (hab : N.Adj a b) :
    ∃ P : Quotient (⟨N.site a, hS (N.site_mem a)⟩ : N.K) ⟨N.site b, hS (N.site_mem b)⟩,
      Φ P = stepValue T a b := by
  obtain ⟨z, hz, -⟩ := id hab.2
  have mk : ∀ {c}, z ∈ N.cell c → ∃ p : Path (⟨N.site c, hS (N.site_mem c)⟩ : N.K)
      ⟨z, hS hz.1.1⟩, ∀ t, (p t : V) ∈ N.cell c := fun {c} hc => by
    have h := (deep_of_subset hS c).joinedIn_site hc
    exact ⟨⟨⟨fun t => ⟨h.somePath t, hS (h.somePath_mem t).1⟩,
      h.somePath.continuous.subtype_mk _⟩, Subtype.ext h.somePath.source,
      Subtype.ext h.somePath.target⟩, h.somePath_mem⟩
  obtain ⟨p, hp⟩ := mk hz.1
  obtain ⟨q, hq⟩ := mk hz.2
  refine ⟨(Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q.symm), ?_⟩
  refine (hΦ _ _).trans ?_
  beta_reduce
  rw [coreCharacter_cell hK hΦ hsmall p hp,
    coreCharacter_cell hK hΦ hsmall q.symm fun t => hq _, cellAt_site hK, cellAt_site hK,
    passValue_self, passValue_self, one_mul, mul_one]
  rw [passValue_mul T (hS hz.1.1) hz.1 (mem_cellAt hK ⟨z, hS hz.1.1⟩) hz.2,
    passValue_of_adj T hab]

/-- Every element of the group of the corners is the value of a loop. -/
lemma exists_loop_of_cellTree (hS : N.S ⊆ N.K) (t : N.CellTree) (hT : T = t.sides)
    (g : CellGroup T) : ∃ P : Quotient (⟨N.site t.root, hS (N.site_mem _)⟩ : N.K)
      ⟨N.site t.root, hS (N.site_mem _)⟩, Φ P = g := by
  have hrefl : ∀ x : N.K, Φ (Path.Homotopic.Quotient.refl x) = 1 := fun x => by
    have := hΦ (Path.Homotopic.Quotient.refl x) (Path.Homotopic.Quotient.refl x)
    rw [Path.Homotopic.Quotient.refl_trans] at this
    exact mul_eq_left.1 this.symm
  have hsymm : ∀ {x y : N.K} (P : Quotient x y), Φ P.symm = (Φ P)⁻¹ := fun {x y} P => by
    refine eq_inv_of_mul_eq_one_left ?_
    have := hΦ P.symm P
    rw [Path.Homotopic.Quotient.symm_trans] at this
    exact this.symm.trans (hrefl y)
  have hpath : ∀ a, ∃ P : Quotient (⟨N.site t.root, hS (N.site_mem _)⟩ : N.K)
      ⟨N.site a, hS (N.site_mem a)⟩, Φ P = 1 := by
    refine t.induction_root ⟨_, hrefl _⟩ fun a ha ⟨P, hP⟩ => ?_
    obtain ⟨Q, hQ⟩ := exists_path_step hK hΦ hsmall hS (t.adj a ha).symm
    refine ⟨P.trans Q, (hΦ _ _).trans ?_⟩
    beta_reduce
    rw [hP, hQ, one_mul, stepValue, show letter T (t.par a) a = [] from ?_]
    · exact map_one _
    have h : T.rel (t.par a) a := hT ▸ t.sides.symm _ _ (t.sides_of_ne ha)
    unfold letter
    rw [dif_neg fun h' => h'.2.2.2.2 h, dif_neg fun h' => h'.2.2.2.2 (T.symm _ _ h)]
  have hgen : g ∈ Subgroup.closure (range (PresentedGroup.of (rels :=
      Set.range fun p => FreeGroup.mk (word T p)))) := by
    rw [PresentedGroup.closure_range_of]; exact Subgroup.mem_top g
  induction hgen using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨e, rfl⟩ := hg
    obtain ⟨⟨a, b⟩, hlt, hab, hda, hdb, ht⟩ := e
    obtain ⟨P, hP⟩ := hpath a
    obtain ⟨P', hP'⟩ := hpath b
    obtain ⟨Q, hQ⟩ := exists_path_step hK hΦ hsmall hS hab
    refine ⟨(P.trans Q).trans P'.symm, ?_⟩
    have h1 := hΦ (P.trans Q) P'.symm
    have h2 := hΦ P Q
    refine h1.trans ?_
    beta_reduce
    rw [show Φ (P.trans Q) = Φ P * Φ Q from h2, hsymm, hP, hP', hQ, one_mul, inv_one, mul_one,
      stepValue]
    unfold letter
    rw [dif_pos ⟨hlt, hab, hda, hdb, ht⟩]
    rfl
  | one => exact ⟨_, hrefl _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P.trans Q, hΦ P Q⟩
  | inv x _ hx =>
    obtain ⟨P, rfl⟩ := hx
    exact ⟨P.symm, hsymm P⟩

end Paths

variable [PathConnectedSpace N.S] {x₀ : N.S}

/-- A gauge in which the values along a tree are trivial. -/
lemma exists_isGauge (hS : N.S ⊆ N.K) (t : N.CellTree) :
    ∃ σ : Fin N.n → FundamentalGroup N.S x₀, IsGauge t.sides σ := by
  let v : Fin N.n → FundamentalGroup N.S x₀ := fun a =>
    N.valueIn x₀ (N.cellOn a ∪ N.cellOn (t.par a)) (N.siteOn a) (N.siteOn (t.par a))
  let f : ℕ → Fin N.n → FundamentalGroup N.S x₀ :=
    fun k => Nat.rec (fun _ => 1) (fun _ prev a => prev (t.par a) * (v a)⁻¹) k
  let σ : Fin N.n → FundamentalGroup N.S x₀ := fun a => f (t.depth a) a
  refine ⟨σ, fun a b hab ht => ?_⟩
  have key : ∀ a, a ≠ t.root → gaugedValue x₀ σ a (t.par a) = 1 := fun a ha => by
    have h : σ a = σ (t.par a) * (v a)⁻¹ := by
      change f (t.depth a) a = _
      rw [← t.depth_par a ha]
    change σ a * v a * (σ (t.par a))⁻¹ = 1
    rw [h, inv_mul_cancel_right, mul_inv_cancel]
  rcases ht with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact key a ha
  · obtain ⟨z, hz, -⟩ := id hab.2
    have hzK := hS hz.1.1
    have h := gaugedValue_mul (x₀ := x₀) σ (z := ⟨z, hz.1.1⟩) hzK hz.1 hz.2 hz.1
    rw [key b hb, mul_one, gaugedValue_self (z := ⟨z, hz.1.1⟩) hzK hz.1] at h
    exact h

/-- The fundamental group of a surface that is all core is a surface group, and that of an
orientable surface if the net is coherent. -/
theorem exists_mulEquiv_surfaceGroup (hK : N.K = N.S) :
    ((∃ g, Nonempty (FundamentalGroup N.S x₀ ≃* PresentedGroup {SurfaceWord.orientableWord g})) ∨
      ∃ k, 1 ≤ k ∧
        Nonempty (FundamentalGroup N.S x₀ ≃* PresentedGroup {SurfaceWord.squaresWord k})) ∧
    (N.IsCoherent →
      ∃ g, Nonempty (FundamentalGroup N.S x₀ ≃*
        PresentedGroup {SurfaceWord.orientableWord g})) := by
  classical
  have hpre : IsPreconnected N.S := isPreconnected_iff_preconnectedSpace.2 inferInstance
  obtain ⟨root, -⟩ := exists_mem_cell x₀.2 (near_of_mem (hK.ge x₀.2) (by norm_num) : N.Near 12 _)
  obtain ⟨t, rfl⟩ := exists_cellTree hK.ge hpre root
  obtain ⟨σ, hσ⟩ := exists_isGauge (x₀ := x₀) hK.ge t
  obtain ⟨Φ, hΦ, hsmall⟩ := exists_coreCharacter hK.le t.sides
  let h : C(N.S, N.K) := ⟨fun y => ⟨y, hK.ge y.2⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨F, hF, hFΦ⟩ := exists_injective_hom (x₀ := x₀) hK.le t.sides σ hσ hΦ hsmall h
    (by exact ContinuousMap.Homotopic.refl _)
  have hsurj : Function.Surjective F := by
    intro g
    have hpc : PathConnectedSpace N.K :=
      isPathConnected_iff_pathConnectedSpace.1
        (hK ▸ isPathConnected_iff_pathConnectedSpace.2 inferInstance)
    let C := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (h x₀)
      (⟨N.site t.root, hK.ge (N.site_mem _)⟩ : N.K))
    obtain ⟨P, hP⟩ := exists_loop_of_cellTree hK.le hΦ hsmall hK.ge t rfl
      ((Φ C)⁻¹ * g⁻¹ * Φ C)
    have hmap : Function.Surjective (FundamentalGroup.map h x₀) := by
      intro q
      refine ⟨Path.Homotopic.Quotient.map q (coreInclusion hK.le), ?_⟩
      change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map q (coreInclusion hK.le)) h = q
      rw [← Path.Homotopic.Quotient.map_comp]
      induction q using Path.Homotopic.Quotient.ind with | mk q => rfl
    obtain ⟨γ, hγ⟩ := hmap (FundamentalGroup.fromPath ((C.trans P).trans C.symm))
    refine ⟨γ, ?_⟩
    rw [hFΦ, hγ]
    change (Φ ((C.trans P).trans C.symm))⁻¹ = g
    have hsymm : Φ C.symm = (Φ C)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ((hΦ _ _).symm.trans ?_)
      rw [Path.Homotopic.Quotient.symm_trans]
      have := hΦ (Path.Homotopic.Quotient.refl _ : Quotient
        (⟨N.site t.root, hK.ge (N.site_mem _)⟩ : N.K) _) (Path.Homotopic.Quotient.refl _)
      rw [Path.Homotopic.Quotient.refl_trans] at this
      exact mul_eq_left.1 this.symm
    rw [show Φ ((C.trans P).trans C.symm) = Φ C * Φ P * Φ C.symm from
      (hΦ _ _).trans (congrArg (· * Φ C.symm) (hΦ _ _)), hP, hsymm]
    group
  let e : FundamentalGroup N.S x₀ ≃* CellGroup t.sides := MulEquiv.ofBijective F ⟨hF, hsurj⟩
  have : Fintype N.CoreCorner := Fintype.ofFinite _
  have : Nonempty N.CoreCorner := by
    obtain ⟨p, -, hp⟩ := (deep_of_subset hK.ge t.root).exists_corner
    exact ⟨⟨p, hp, mem_core_of_isCorner hK.ge hp⟩⟩
  have h2 := fun a => letterCount_univ hK.ge t.sides a
  have hone := fun S => t.exists_letterCount_eq_one hK.ge hpre S
  refine ⟨?_, fun hco => ?_⟩
  · rcases SurfaceWord.exists_mulEquiv_surfaceGroup (word t.sides) h2 hone (t.oneVertex hK.ge) with
      ⟨g, -, ⟨f⟩⟩ | ⟨-, k, hk, -, ⟨f⟩⟩
    exacts [Or.inl ⟨g, ⟨e.trans f⟩⟩, Or.inr ⟨k, hk, ⟨e.trans f⟩⟩]
  · obtain ⟨g, -, ⟨f⟩⟩ := SurfaceWord.exists_mulEquiv_orientableWord (word t.sides) h2 hone
      (t.oneVertex hK.ge)
      (fun a s => exists_mem_word hco t.sides (fun p hp => mem_core_of_isCorner hK.ge hp) a s)
    exact ⟨g, ⟨e.trans f⟩⟩

end SiteNet

end Canon.SurfaceCells
