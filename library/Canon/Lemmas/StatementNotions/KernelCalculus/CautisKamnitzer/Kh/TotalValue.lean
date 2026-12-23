/-
The total cohomology at the point and its degree pieces.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.TransformValues
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ShiftTwistHomology
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.CompletePartialOrder

/-!
# The total cohomology at the point

The sum of all bigraded pieces of the cohomology of an object on `Y₀` is a functor to vector
spaces that forgets a twist followed by a shift, up to moving the bidegrees.  The pieces are
independent and span, and on an object of one height `i - j` the piece of the quantum degree `q`
is that of the weight `-q`.

## Main results

* `KernelCalculus.CautisKamnitzer.totalValue`, `KernelCalculus.CautisKamnitzer.totalShiftIso`
* `KernelCalculus.CautisKamnitzer.totalPart`,
  `KernelCalculus.CautisKamnitzer.totalShiftIso_mem_totalPart`
* `KernelCalculus.CautisKamnitzer.degreePart_properties`,
  `KernelCalculus.CautisKamnitzer.mem_degreePart_of_mem_totalPart` -/

open CategoryTheory Limits AlgebraicGeometry KernelCalculus.AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable (w : Fin 2 → ℤ) (N : ℕ)

/-- **The sum of all bigraded pieces of the cohomology at the point.** -/
def totalValue : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules ⥤ ModuleCat.{0} ℂ where
  obj X := ModuleCat.of ℂ (DirectSum (ℤ × ℤ) fun p => (pointPiece w N p.1 p.2).obj X)
  map f := ModuleCat.ofHom (DirectSum.lmap fun p => ((pointPiece w N p.1 p.2).map f).hom)
  map_id X := ModuleCat.hom_ext (DirectSum.linearMap_ext ℂ fun p => LinearMap.ext fun v => by
    simp)
  map_comp f g := ModuleCat.hom_ext (DirectSum.linearMap_ext ℂ fun p => LinearMap.ext fun v => by
    simp)

/-- The vector space of one bidegree. -/
@[reducible]
def pieceSpace (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) (p : ℤ × ℤ) :
    Type :=
  (pointPiece w N p.1 p.2).obj X

/-- The inclusion of one bigraded piece. -/
def totalInclusion (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) (p : ℤ × ℤ) :
    (pointPiece w N p.1 p.2).obj X →ₗ[ℂ] (totalValue w N).obj X :=
  DirectSum.lof ℂ (ℤ × ℤ) (pieceSpace w N X) p

/-- The piece of the bidegree `p`. -/
def totalPart (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) (p : ℤ × ℤ) :
    Submodule ℂ ((totalValue w N).obj X) :=
  LinearMap.range (totalInclusion w N X p)

variable {N}

/-- The projection to one bigraded piece. -/
def totalProjection (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) (p : ℤ × ℤ) :
    (totalValue w N).obj X →ₗ[ℂ] (pointPiece w N p.1 p.2).obj X :=
  DirectSum.component ℂ (ℤ × ℤ) (pieceSpace w N X) p

/-- The pieces are independent and span. -/
theorem isInternal_totalPart (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) :
    iSupIndep (totalPart w N X) ∧ iSup (totalPart w N X) = ⊤ := by
  refine ⟨fun p => Submodule.disjoint_def.2 fun v hv hv' => ?_, top_unique fun v _ => ?_⟩
  · obtain ⟨u, rfl⟩ := hv
    have h : totalProjection w X p (totalInclusion w N X p u) = 0 := by
      refine LinearMap.mem_ker.1 ((iSup₂_le fun q hq => ?_ : (⨆ q, ⨆ (_ : q ≠ p),
        totalPart w N X q) ≤ LinearMap.ker (totalProjection w X p)) hv')
      rintro _ ⟨z, rfl⟩
      exact LinearMap.mem_ker.2 (DFinsupp.single_eq_of_ne (β := pieceSpace w N X) hq.symm)
    rw [show totalProjection w X p (totalInclusion w N X p u) = u from
      DirectSum.component.lof_self (M := pieceSpace w N X) ℂ p u] at h
    rw [h, map_zero]
  · have key : ∀ v : DirectSum (ℤ × ℤ) fun p => (pointPiece w N p.1 p.2).obj X,
        (show (totalValue w N).obj X from v) ∈ iSup (totalPart w N X) := fun v => by
      induction v using DirectSum.induction_on with
      | zero => exact zero_mem _
      | of p u => exact Submodule.mem_iSup_of_mem p ⟨u, rfl⟩
      | add u z hu hz => exact add_mem hu hz
    exact key v

/-- Morphisms keep the pieces. -/
theorem map_mem_totalPart {X Y : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules}
    (f : X ⟶ Y) {p : ℤ × ℤ} {v : (totalValue w N).obj X} (hv : v ∈ totalPart w N X p) :
    ((totalValue w N).map f).hom v ∈ totalPart w N Y p := by
  obtain ⟨u, rfl⟩ := hv
  exact ⟨((pointPiece w N p.1 p.2).map f).hom u,
    (DirectSum.lmap_lof (M := pieceSpace w N X) (N := pieceSpace w N Y)
      (fun p => ((pointPiece w N p.1 p.2).map f).hom) p u).symm⟩

/-- A twist by `t` and a shift by `a` move the bidegree `(i, j)` to `(i + a, j - t)`. -/
def pointPieceShiftIso (t a i j i' j' : ℤ) (hi : a + i = i') (hj : j - t = j') :
    ((chartDiagram (Nat.zero_le N) 2 w).derivedTwist t ⋙ shiftFunctor _ a) ⋙ pointPiece w N i j ≅
      pointPiece w N i' j' :=
  Functor.isoWhiskerRight (((chartDiagram (Nat.zero_le N) 2 w).derivedTwist t).commShiftIso a).symm
      _ ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (homologyShiftTwistIso a t i i' hi) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.homologyFunctor _ i')
      (NatIso.ofComponents
        (fun M => valueIso (chartDiagram (Nat.zero_le N) 2 w) M
          (A := ⟨⟨Finset.univ, Finset.univ_nonempty⟩, j - t⟩) hj)
        fun φ => valueIso_naturality _ φ _)

/-- The twist by `t` followed by the shift by `a`. -/
@[reducible] def twistShift (N : ℕ) (t a : ℤ) :
    DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules ⥤
      DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules :=
  (chartDiagram (Nat.zero_le N) 2 w).derivedTwist t ⋙ shiftFunctor _ a

/-- The piece of a bidegree of a twist and shift is the piece of the moved bidegree. -/
def pieceShift (t a : ℤ) (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules)
    (p q : ℤ × ℤ) (h : a + p.1 = q.1) (h' : p.2 - t = q.2) :
    pieceSpace w N ((twistShift w N t a).obj X) p ≃ₗ[ℂ] pieceSpace w N X q :=
  ((pointPieceShiftIso w t a p.1 p.2 q.1 q.2 h h').app X).toLinearEquiv

/-- Moving a piece is natural. -/
theorem pieceShift_naturality (t a : ℤ)
    {X Y : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules} (f : X ⟶ Y) (p q : ℤ × ℤ)
    (h : a + p.1 = q.1) (h' : p.2 - t = q.2) (v : pieceSpace w N ((twistShift w N t a).obj X) p) :
    pieceShift w t a Y p q h h'
      (((pointPiece w N p.1 p.2).map ((twistShift w N t a).map f)).hom v) =
      ((pointPiece w N q.1 q.2).map f).hom (pieceShift w t a X p q h h' v) :=
  ConcreteCategory.congr_hom
    ((pointPieceShiftIso w t a p.1 p.2 q.1 q.2 h h').hom.naturality f) v

/-- A moved vector moved back. -/
theorem lof_pieceShift_symm (t a : ℤ)
    (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) {p p' q : ℤ × ℤ}
    (h : a + p.1 = q.1) (h' : p.2 - t = q.2) (g : a + p'.1 = q.1) (g' : p'.2 - t = q.2)
    (hp : p' = p)
    (v : pieceSpace w N ((twistShift w N t a).obj X) p) :
    DirectSum.lof ℂ _ (pieceSpace w N ((twistShift w N t a).obj X)) p'
        ((pieceShift w t a X p' q g g').symm (pieceShift w t a X p q h h' v)) =
      DirectSum.lof ℂ _ (pieceSpace w N ((twistShift w N t a).obj X)) p v := by
  subst hp
  rw [LinearEquiv.symm_apply_apply]

/-- A vector moved back and moved. -/
theorem lof_pieceShift (t a : ℤ)
    (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) {p q q' : ℤ × ℤ}
    (h : a + p.1 = q.1) (h' : p.2 - t = q.2) (g : a + p.1 = q'.1) (g' : p.2 - t = q'.2)
    (hq : q' = q)
    (v : pieceSpace w N X q) :
    DirectSum.lof ℂ _ (pieceSpace w N X) q'
        (pieceShift w t a X p q' g g' ((pieceShift w t a X p q h h').symm v)) =
      DirectSum.lof ℂ _ (pieceSpace w N X) q v := by
  subst hq
  rw [LinearEquiv.apply_symm_apply]

/-- The sum of a twist and a shift to the sum. -/
def totalShiftHom (t a : ℤ) (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) :
    DirectSum (ℤ × ℤ) (pieceSpace w N ((twistShift w N t a).obj X)) →ₗ[ℂ]
      DirectSum (ℤ × ℤ) (pieceSpace w N X) :=
  DirectSum.toModule ℂ _ _ fun p => DirectSum.lof ℂ _ (pieceSpace w N X) (a + p.1, p.2 - t) ∘ₗ
    (pieceShift w t a X p (a + p.1, p.2 - t) rfl rfl).toLinearMap

/-- The sum to the sum of a twist and a shift. -/
def totalShiftInv (t a : ℤ) (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) :
    DirectSum (ℤ × ℤ) (pieceSpace w N X) →ₗ[ℂ]
      DirectSum (ℤ × ℤ) (pieceSpace w N ((twistShift w N t a).obj X)) :=
  DirectSum.toModule ℂ _ _ fun q =>
    DirectSum.lof ℂ _ (pieceSpace w N ((twistShift w N t a).obj X)) (-a + q.1, q.2 + t) ∘ₗ
      (pieceShift w t a X (-a + q.1, q.2 + t) q (add_neg_cancel_left a q.1)
        (add_sub_cancel_right q.2 t)).symm.toLinearMap

/-- The sum of a twist and a shift, moved to the sum. -/
def totalShiftEquiv (t a : ℤ) (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) :
    DirectSum (ℤ × ℤ) (pieceSpace w N ((twistShift w N t a).obj X)) ≃ₗ[ℂ]
      DirectSum (ℤ × ℤ) (pieceSpace w N X) :=
  LinearEquiv.ofLinearMap (totalShiftHom w t a X) (totalShiftInv w t a X)
    (DirectSum.linearMap_ext ℂ fun q => LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, totalShiftHom, totalShiftInv,
        DirectSum.toModule_lof, LinearEquiv.coe_coe]
      exact lof_pieceShift w t a X _ _ _ _ (Prod.ext (by simp) (by simp)) v)
    (DirectSum.linearMap_ext ℂ fun p => LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, totalShiftHom, totalShiftInv,
        DirectSum.toModule_lof, LinearEquiv.coe_coe]
      exact lof_pieceShift_symm w t a X _ _ _ _ (Prod.ext (by simp) (by simp)) v)

/-- The moved sum is natural. -/
theorem totalShiftHom_naturality (t a : ℤ)
    {X Y : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules} (f : X ⟶ Y) :
    totalShiftHom w t a Y ∘ₗ DirectSum.lmap (M := pieceSpace w N ((twistShift w N t a).obj X))
        (N := pieceSpace w N ((twistShift w N t a).obj Y))
        (fun p => ((pointPiece w N p.1 p.2).map ((twistShift w N t a).map f)).hom) =
      DirectSum.lmap (M := pieceSpace w N X) (N := pieceSpace w N Y)
        (fun p => ((pointPiece w N p.1 p.2).map f).hom) ∘ₗ totalShiftHom w t a X :=
  DirectSum.linearMap_ext ℂ fun p => LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, totalShiftHom, DirectSum.toModule_lof, DirectSum.lmap_lof,
      LinearEquiv.coe_coe]
    exact congrArg _ (pieceShift_naturality w t a f p _ rfl rfl v)

/-- **A twist and a shift are forgotten.** -/
def totalShiftIso (t a : ℤ) : twistShift w N t a ⋙ totalValue w N ≅ totalValue w N :=
  NatIso.ofComponents (fun X => (totalShiftEquiv w t a X).toModuleIso)
    fun f => ModuleCat.hom_ext (totalShiftHom_naturality w t a f)

/-- The forgotten twist and shift move the pieces. -/
theorem totalShiftIso_mem_totalPart (t a : ℤ)
    (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) {p : ℤ × ℤ}
    {v : (totalValue w N).obj ((twistShift w N t a).obj X)}
    (hv : v ∈ totalPart w N _ p) :
    ((totalShiftIso w t a).hom.app X).hom v ∈ totalPart w N X (a + p.1, p.2 - t) := by
  obtain ⟨u, rfl⟩ := hv
  refine ⟨pieceShift w t a X p _ rfl rfl u, ?_⟩
  show DirectSum.lof ℂ _ (pieceSpace w N X) (a + p.1, p.2 - t) _ =
    totalShiftHom w t a X (DirectSum.lof ℂ _ (pieceSpace w N ((twistShift w N t a).obj X)) p u)
  simp only [totalShiftHom, DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe]

/-- The piece of the quantum degree `q` of an object of height `r`. -/
def degreePart (r : ℤ) (X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) (q : ℤ) :
    Submodule ℂ ((totalValue w N).obj X) :=
  totalPart w N X (r - q, -q)

/-- A piece of height `r` is a degree piece. -/
theorem mem_degreePart_of_mem_totalPart {r : ℤ}
    {X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules} {i j : ℤ} (h : i - j = r)
    {v : (totalValue w N).obj X} (hv : v ∈ totalPart w N X (i, j)) :
    v ∈ degreePart w r X (-j) := by
  rw [degreePart, show r - -j = i by omega, neg_neg]
  exact hv

/-- **The degree pieces of an object of one height** are independent, span and have the dimensions
of the weight pieces. -/
theorem degreePart_properties {r : ℤ}
    {X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules} (d : ℤ → ℕ)
    (hX : ∀ i j, Module.Finite ℂ ((pointPiece w N i j).obj X) ∧
      Module.finrank ℂ ((pointPiece w N i j).obj X) = if i - j = r then d (-j) else 0) :
    iSupIndep (degreePart w r X) ∧ iSup (degreePart w r X) = ⊤ ∧
      ∀ q, Module.Finite ℂ (degreePart w r X q) ∧ Module.finrank ℂ (degreePart w r X q) = d q := by
  obtain ⟨hind, htop⟩ := isInternal_totalPart w X
  refine ⟨hind.comp fun q q' h => ?_, top_unique (htop ▸ iSup_le fun p => ?_), fun q => ?_⟩
  · simpa using congrArg Prod.snd h
  · obtain ⟨i, j⟩ := p
    by_cases h : i - j = r
    · exact le_trans (fun v hv => mem_degreePart_of_mem_totalPart w h hv)
        (le_iSup (degreePart w r X) (-j))
    · rintro _ ⟨u, rfl⟩
      obtain ⟨hF, hr⟩ := hX i j
      rw [if_neg h] at hr
      have : Subsingleton ((pointPiece w N i j).obj X) := Module.finrank_zero_iff.1 hr
      rw [show u = 0 from @Subsingleton.elim ((pointPiece w N i j).obj X) this u 0, map_zero]
      exact zero_mem _
  · obtain ⟨hF, hr⟩ := hX (r - q) (-q)
    rw [if_pos (by omega), neg_neg] at hr
    let e : (pointPiece w N (r - q) (-q)).obj X ≃ₗ[ℂ] degreePart w r X q :=
      LinearEquiv.ofInjective (totalInclusion w N X (r - q, -q)) (DirectSum.of_injective _)
    exact ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans hr⟩

/-- **A shift and twist of the structure sheaf has a line as its total cohomology.** -/
theorem exists_span_totalValue_unit (s t : ℤ) :
    ∃ g : (totalValue w N).obj
      ((GradedRingDiagram.shiftTwist _ s t).obj (pointUnit w N)), Submodule.span ℂ {g} = ⊤ := by
  let O := pointUnit w N
  obtain ⟨e₀⟩ := nonempty_transform_flatKernel_nil w (N := N)
  obtain ⟨-, htop, hd⟩ := degreePart_properties w (r := 0) (X := O)
    (fun q => if q = 0 then 1 else 0) fun i j => by
      obtain ⟨hF, hr⟩ := finrank_pointPiece_flatKernel w (W := []) rfl (Nat.zero_le N) i j
      let f := ((pointPiece w N i j).mapIso e₀).toLinearEquiv
      refine ⟨Module.Finite.equiv f, f.finrank_eq.symm.trans (hr.trans ?_)⟩
      rw [Diagram.FlatWord.numCircles_nil, Diagram.FlatWord.shiftCount_zero, ← ite_and]
      exact if_congr (by simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]; omega) rfl rfl
  have hbot : ∀ q, q ≠ 0 → degreePart w 0 O q = ⊥ := fun q hq => by
    have := (hd q).1
    exact Submodule.finrank_eq_zero.1 ((hd q).2.trans (if_neg hq))
  have h0 : degreePart w 0 O 0 = ⊤ := top_unique (htop ▸ iSup_le fun q => by
    rcases eq_or_ne q 0 with rfl | hq
    · exact le_rfl
    · rw [hbot q hq]
      exact bot_le)
  have := (hd 0).1
  obtain ⟨g, -, hg⟩ := finrank_eq_one_iff'.1 ((hd 0).2.trans (if_pos rfl))
  let e : (totalValue w N).obj ((GradedRingDiagram.shiftTwist _ s t).obj O) ≅
      (totalValue w N).obj O :=
    (totalValue w N).mapIso
      ((((chartDiagram (Nat.zero_le N) 2 w).derivedTwist t).commShiftIso s).app O) ≪≫
      (totalShiftIso w t s).app O
  refine ⟨e.toLinearEquiv.symm g.1, top_unique fun v _ => ?_⟩
  obtain ⟨c, hc⟩ := hg ⟨e.toLinearEquiv v, h0 ▸ Submodule.mem_top⟩
  refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
  rw [← map_smul]
  exact e.toLinearEquiv.symm_apply_eq.2 (congrArg Subtype.val hc)

end KernelCalculus.CautisKamnitzer

end
