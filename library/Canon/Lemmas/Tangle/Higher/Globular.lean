import Canon.Tangle.Higher.Tang
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Globularity of the space of framed tangles

Where a direction has a single interval the projection of a tangle to the coordinates from this
direction on is a submersion at every point.  So a tangle may then be cut down, in all these
directions, to any smaller family of boxes with intervals in any position, and sliding the
intervals of a level to a selection of them is a homotopy from the identity to the simplicial
structure map of the selection.

## Main definitions

* `HigherTangle.TangSimplex.cutDown`: the part of a tangle over a smaller family of boxes with
  new intervals.

## Main results

* `HigherTangle.Tang.mk_map_eq_id`: an endomorphism of a level with a single interval in the
  direction `i` that fixes the directions before `i` acts as a map homotopic to the identity.
* `HigherTangle.Tang.isEssentiallyConstant_freeze`: the space of framed tangles is essentially
  constant in the directions after an index `0`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherTangle

open HigherBord

variable {r e n l m : ℕ} {k k' : Fin (e + n) → ℕ}

/-- The part of a family of framed tangles over a smaller family of boxes, with new intervals `J`
over which it is cut submersively, with the restricted framings. -/
noncomputable def TangSimplex.cutDown (σ : TangSimplex r e n k l)
    (J : ∀ i : Fin (e + n), IntSimplex (k' i) l) (hJ : boxFamily J ⊆ boxFamily σ.I)
    (hcut : ∀ i j, ∀ x ∈ σ.M, x.2 ∈ boxFamily J → (J i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (J i).b j x.2.2 →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj r (e + n) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) :
    TangSimplex r e n k' l where
  I := J
  M := σ.M ∩ Prod.snd ⁻¹' boxFamily J
  subset_box _ hx := hx.2
  isBounded := σ.simplicial_isBounded _
  isClosed x hx hbox :=
    ⟨σ.isClosed x (closure_mono Set.inter_subset_left hx) (hJ hbox), hbox⟩
  proper K hK hKc := by
    have h : σ.M ∩ Prod.snd ⁻¹' boxFamily J ∩ Prod.snd ⁻¹' K = σ.M ∩ Prod.snd ⁻¹' K := by
      ext x
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hK h.2⟩, h.2⟩⟩
    rw [h]
    exact σ.proper K (hK.trans hJ) hKc
  submersion x hx := σ.simplicial_submersion J x hx.1 hx.2
  cut_submersive i j x hx h1 h2 := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r J
    rw [Total.image_inter_box σ.M J hW]
    exact (hcut i j x hx.1 hx.2 h1 h2).inter_open hWo ((hW x).2 hx.2)
  framing s := (σ.framing s).restrict (isOpen_setOf_mem_boxFamily r J s)
  continuous_framing := σ.continuous_framing.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk fun p => p.1.2.1).prodMk
      continuous_snd)

/-- Where a family of tangles lies over an interval of the direction `i` it is submersive onto
the coordinates from any later direction on. -/
theorem TangSimplex.cut_submersive_of_le (σ : TangSimplex r e n k l) {i i' : Fin (e + n)}
    (hii : i ≤ i') (j : Fin (k i + 1)) (x : Total r (e + n) l) (hx : x ∈ σ.M)
    (h1 : (σ.I i).a j x.2.2 ≤ x.2.1 i) (h2 : x.2.1 i ≤ (σ.I i).b j x.2.2) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj r (e + n) l i')
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  let q : ({j : Fin (e + n) // i ≤ j} → ℝ) × (Fin (l + 1) → ℝ) →ₗ[ℝ]
      ({j : Fin (e + n) // i' ≤ j} → ℝ) × (Fin (l + 1) → ℝ) :=
    ((LinearMap.funLeft ℝ ℝ fun j => (⟨j.1, hii.trans j.2⟩ : {j : Fin (e + n) // i ≤ j}))).prodMap
      LinearMap.id
  have hq : q.comp (cutProj r (e + n) l i) = cutProj r (e + n) l i' := rfl
  rw [← hq]
  refine (σ.cut_submersive i j x hx h1 h2).mono q (fun w' hw' => ?_) fun w hw => ⟨trivial, hw.2⟩
  refine ⟨(fun j => if h : i' ≤ j.1 then w'.1 ⟨j.1, h⟩ else 0, w'.2),
    ⟨Submodule.mem_top, hw'.2⟩, Prod.ext (funext fun j => ?_) rfl⟩
  exact dif_pos j.2

/-- The family of boxes of a convex combination of intervals with a selection of them lies in
the family of boxes of the intervals. -/
theorem boxFamily_conv_reindex_subset (c : Fin (l + 1) → ℝ)
    (I : ∀ i : Fin (e + n), IntSimplex (k i) l)
    (g : ∀ i : Fin (e + n), Fin (k i + 1) →o Fin (k i + 1)) :
    boxFamily (fun i => IntSimplex.conv c (I i) ((I i).reindex (g i))) ⊆ boxFamily I := by
  intro q hq i
  obtain ⟨h1, h2⟩ := hq i
  have h0 := Real.smoothTransition.nonneg (ExtSimplex.affine c q.2)
  have ha := mul_le_mul_of_nonneg_left ((I i).a_mono 0 (g i 0) (Fin.zero_le _) q.2) h0
  have hb := mul_le_mul_of_nonneg_left
    ((I i).b_mono (g i (Fin.last (k i))) (Fin.last (k i)) (Fin.le_last _) q.2) h0
  change (1 - _) * (I i).a 0 q.2 + _ * (I i).a (g i 0) q.2 < _ at h1
  change _ < (1 - _) * (I i).b (Fin.last (k i)) q.2 +
    _ * (I i).b (g i (Fin.last (k i))) q.2 at h2
  constructor <;> nlinarith

/-- The family of framed tangles in which the intervals have slid towards a selection of them
that fixes the directions before a direction `i` with a single interval, with weight the smooth
transition of the affine function with the values `c` at the vertices. -/
noncomputable def TangSimplex.slide (σ : TangSimplex r e n k l) {i : Fin (e + n)} (hi : k i = 0)
    (g : ∀ i : Fin (e + n), Fin (k i + 1) →o Fin (k i + 1)) (hg : ∀ j, j < i → g j = OrderHom.id)
    (c : Fin (l + 1) → ℝ) : TangSimplex r e n k l :=
  σ.cutDown (fun j => IntSimplex.conv c (σ.I j) ((σ.I j).reindex (g j)))
    (boxFamily_conv_reindex_subset c σ.I g) fun i' j x hx _ h1 h2 => by
      rcases lt_or_ge i' i with h | h
      · simp only [hg i' h, IntSimplex.reindex_id, IntSimplex.conv_self] at h1 h2
        exact σ.cut_submersive i' j x hx h1 h2
      · obtain ⟨ha, hb⟩ := σ.subset_box x hx i
        refine σ.cut_submersive_of_le h 0 x hx ha.le ?_
        rw [show (0 : Fin (k i + 1)) = Fin.last (k i) from Fin.ext hi.symm]
        exact hb.le

/-- Two families cut down from one family with equal intervals are equal. -/
theorem TangSimplex.ext_cutDown (σ : TangSimplex r e n k l)
    {τ τ' : TangSimplex r e n k' l} (hI : τ.I = τ'.I) (hM : τ.M = τ'.M) (hτ : τ.M ⊆ σ.M)
    (h : ∀ s v (hv : v ∈ fibre τ.M s) t,
      (τ.framing s).toFun ⟨v, hv⟩ t = (σ.framing s).toFun ⟨v, hτ hv⟩ t)
    (h' : ∀ s v (hv : v ∈ fibre τ'.M s) t,
      (τ'.framing s).toFun ⟨v, hv⟩ t = (σ.framing s).toFun ⟨v, hτ (hM.symm.subset hv)⟩ t) :
    τ = τ' :=
  TangSimplex.ext_framing (PBordSimplex.ext hI hM) fun s v hv hv' t =>
    (h s v hv t).trans (h' s v hv' t).symm

/-- Sliding commutes with restriction of the parameter. -/
theorem TangSimplex.slide_spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : TangSimplex r e n k l)
    {i : Fin (e + n)} (hi : k i = 0) (g : ∀ i : Fin (e + n), Fin (k i + 1) →o Fin (k i + 1))
    (hg : ∀ j, j < i → g j = OrderHom.id) (c : Fin (l + 1) → ℝ) :
    (σ.slide hi g hg c).spatial f = (σ.spatial f).slide hi g hg (c ∘ f) := by
  have hI : (fun j => (IntSimplex.conv c (σ.I j) ((σ.I j).reindex (g j))).spatial f) =
      fun j => IntSimplex.conv (c ∘ f) ((σ.I j).spatial f) (((σ.I j).spatial f).reindex (g j)) :=
    funext fun j => IntSimplex.conv_spatial f c _ _
  refine TangSimplex.ext_cutDown (σ.spatial f) hI ?_ (fun x hx => hx.1)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  exact congrArg (fun B => Total.map f ⁻¹' σ.M ∩ Prod.snd ⁻¹' B) (congrArg boxFamily hI)

/-- With the weight `0` at all vertices sliding does nothing. -/
theorem TangSimplex.slide_eq_self (σ : TangSimplex r e n k l) {i : Fin (e + n)} (hi : k i = 0)
    (g : ∀ i : Fin (e + n), Fin (k i + 1) →o Fin (k i + 1)) (hg : ∀ j, j < i → g j = OrderHom.id)
    {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 0) : σ.slide hi g hg c = σ := by
  have hI : (fun j => IntSimplex.conv c (σ.I j) ((σ.I j).reindex (g j))) = σ.I :=
    funext fun j => IntSimplex.conv_eq_left hc _ _
  refine TangSimplex.ext_cutDown σ hI ?_ (fun x hx => hx.1) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
  change σ.M ∩ Prod.snd ⁻¹' boxFamily _ = σ.M
  rw [hI]
  exact Set.inter_eq_left.2 σ.subset_box

/-- With the weight `1` at all vertices sliding selects the intervals. -/
theorem TangSimplex.slide_eq_reindex (σ : TangSimplex r e n k l) {i : Fin (e + n)} (hi : k i = 0)
    (g : ∀ i : Fin (e + n), Fin (k i + 1) →o Fin (k i + 1)) (hg : ∀ j, j < i → g j = OrderHom.id)
    {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 1) : σ.slide hi g hg c = σ.reindex g := by
  have hI : (fun j => IntSimplex.conv c (σ.I j) ((σ.I j).reindex (g j))) =
      fun j => (σ.I j).reindex (g j) :=
    funext fun j => IntSimplex.conv_eq_right hc _ _
  exact TangSimplex.ext_cutDown σ hI
    (congrArg (fun B => σ.M ∩ Prod.snd ⁻¹' B) (congrArg boxFamily hI)) (fun x hx => hx.1)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- The homotopy of a level with a single interval in the direction `i` that slides the
intervals towards a selection of them that fixes the directions before `i`. -/
noncomputable def Tang.sliding (r e n : ℕ) (x : Fin (e + n) → SimplexCategory) {i : Fin (e + n)}
    (hi : (x i).len = 0) (g : x ⟶ x) (hg : ∀ j, j < i → g j = 𝟙 (x j)) :
    (Tang r e n).obj (op x) ⊗ (Δ[1] : SSet.{0}) ⟶ (Tang r e n).obj (op x) where
  app L := TypeCat.ofHom fun p =>
    TangSimplex.slide p.1 hi (fun j => (g j).toOrderHom)
      (fun j hj => by rw [hg j hj]; rfl)
      (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ))
  naturality L L' f := by
    ext p : 3
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
    exact (TangSimplex.slide_spatial f.unop.toOrderHom p.1 hi (fun j => (g j).toOrderHom)
      (fun j hj => by rw [hg j hj]; rfl)
      (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ))).symm

/-- An endomorphism of a level with a single interval in the direction `i` that fixes the
directions before `i` acts on the space of framed tangles as a map homotopic to the identity. -/
theorem Tang.mk_map_eq_id (r e n : ℕ) (x : Fin (e + n) → SimplexCategory) {i : Fin (e + n)}
    (hi : (x i).len = 0) (g : x ⟶ x) (hg : ∀ j, j < i → g j = 𝟙 (x j)) :
    HigherCat.HomotopyClass.mk ((Tang r e n).map g.op) =
      HigherCat.HomotopyClass.mk (𝟙 ((Tang r e n).obj (op x))) := by
  refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
    (⟨{ h := Tang.sliding r e n x hi g hg
        h₀ := ?_
        h₁ := ?_
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }⟩ : Nonempty (SSet.Homotopy (𝟙 _) ((Tang r e n).map g.op))).some).symm
  · ext L σ
    exact TangSimplex.slide_eq_self σ hi (fun j => (g j).toOrderHom)
      (fun j hj => by rw [hg j hj]; rfl)
      (c := fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₀.app L σ).2).toOrderHom j : ℕ) : ℝ))
      fun j => Nat.cast_zero
  · ext L σ
    exact TangSimplex.slide_eq_reindex σ hi (fun j => (g j).toOrderHom)
      (fun j hj => by rw [hg j hj]; rfl)
      (c := fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₁.app L σ).2).toOrderHom j : ℕ) : ℝ))
      fun j => Nat.cast_one

/-- The space of framed tangles is essentially constant behind an index `0`: for all values of
the indices before the `i`-th, with the `i`-th index `0`, the degeneracy maps in the later
directions are weak homotopy equivalences. -/
theorem Tang.isEssentiallyConstant_freeze (r e n : ℕ) (i : Fin (e + n))
    (k : Fin (e + n) → SimplexCategory) :
    HigherCat.IsEssentiallyConstant ((HigherCat.freezeFunctor i k).op ⋙ Tang r e n) := by
  intro y
  let F := HigherCat.freezeFunctor i k
  let v : HigherCat.zeroIndex (e + n) ⟶ y := fun j => SimplexCategory.const ⦋0⦌ (y j) 0
  have hv : v ≫ HigherCat.toZero y = 𝟙 _ := funext fun _ => Subsingleton.elim _ _
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ ((Tang r e n).map (F.map v).op) ?_ ?_
  · change HigherCat.HomotopyClass.mk
      ((Tang r e n).map (F.map (HigherCat.toZero y)).op ≫ (Tang r e n).map (F.map v).op) = _
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, hv, CategoryTheory.Functor.map_id, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  · change HigherCat.HomotopyClass.mk
      ((Tang r e n).map (F.map v).op ≫ (Tang r e n).map (F.map (HigherCat.toZero y)).op) = _
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp]
    refine Tang.mk_map_eq_id r e n (F.obj y) (i := i) ?_ _ fun j hj => ?_
    · simp [F, HigherCat.freezeFunctor]
    · simp only [F, HigherCat.freezeFunctor, Functor.pi'_map]
      have h := Functor.congr_hom (if_pos hj : (if j < i then
        (Functor.const (Fin (e + n) → SimplexCategory)).obj (k j) else if j = i then
          (Functor.const _).obj ⦋0⦌ else Pi.eval (fun _ => SimplexCategory) j) = _)
        (HigherCat.toZero y ≫ v)
      rw [h]
      simp
      rfl

end HigherTangle
