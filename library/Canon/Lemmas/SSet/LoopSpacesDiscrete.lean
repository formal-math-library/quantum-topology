import Canon.Lemmas.SSet.ContractibleKan
import Canon.Lemmas.SSet.HomSpaceKanComplex
import Canon.AlgebraicTopology.Quasicategory.HomotopyGroups
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Spheres in a Kan complex with trivial loop spaces

A Kan complex whose homotopy groups of positive degree at a point `v` vanish has a filler for
every sphere with vertices in the component of `v`.  By induction on the degree: two simplices
with the same boundary are homotopic relative to it once the spheres of the loop space fill, and
a horn filler moved along such a homotopy fills the sphere.  Conversely, a Kan complex with a
trivial fibration to a discrete simplicial set has contractible loop spaces.

## Main results

* `SSet.exists_filler_of_subsingleton_homotopyGroup`: the spheres fill.
* `SSet.subsingleton_homotopyGroup_of_fillers`: the converse.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite HomotopicalAlgebra

noncomputable section

namespace SSet

open KanHomotopy HomSpaceKan modelCategoryQuillen

variable {K : SSet.{u}}

/-- Vertices of a Kan complex in one component are joined by an edge. -/
theorem nonempty_edge_of_π₀_eq [KanComplex K] {a b : K _⦋0⦌} (h : π₀.mk a = π₀.mk b) :
    Nonempty (Edge a b) := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel _ _ h => exact h
  | refl x => exact ⟨Edge.id x⟩
  | symm _ _ _ ih => exact exists_edge_symm ih.some
  | trans _ _ _ _ _ ih₁ ih₂ => exact exists_edge_trans ih₁.some ih₂.some

/-- A Kan fibration lifts an edge with a prescribed source. -/
theorem exists_edge_over_of_fibration {E B : SSet.{u}} (ρ : E ⟶ B) [Fibration ρ] (x : E _⦋0⦌)
    {y : B _⦋0⦌} (e : Edge (ρ.app _ x) y) :
    ∃ x' : E _⦋0⦌, ρ.app _ x' = y ∧ Nonempty (Edge x x') := by
  have hl : HasLiftingProperty (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ρ :=
    anodyneExtensions.horn_ι (n := 1) 0 ρ (by
      rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  have sq : CommSq ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ const x)
      (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ρ (yonedaEquiv.symm e.edge) := ⟨by
    apply horn.hom_ext
    intro j hj
    obtain rfl : j = 1 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
    rw [← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc,
      horn.ι_ι_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
      e.src_eq, SSet.const_comp, SSet.comp_const, yonedaEquiv_const]⟩
  refine ⟨yonedaEquiv (stdSimplex.δ 0 ≫ sq.lift), ?_, ⟨Edge.mk (yonedaEquiv sq.lift) ?_ ?_⟩⟩
  · rw [← yonedaEquiv_comp, Category.assoc, sq.fac_right, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply, e.tgt_eq]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 0 1 (by decide), Category.assoc, sq.fac_left,
      horn.ι_ι_assoc, comp_const, yonedaEquiv_const]
  · exact (stdSimplex.yonedaEquiv_δ_comp _ _).symm

/-- A homotopy of the restriction of a map along a monomorphism extends to a homotopy of the
map. -/
theorem exists_homotopy_extension_of_mono [KanComplex K] {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (f : B ⟶ K) {g : A ⟶ K} (H : Homotopy (i ≫ f) g) :
    ∃ f' : B ⟶ K, i ≫ f' = g ∧ Nonempty (Homotopy f f') := by
  obtain ⟨w, hw, ⟨e⟩⟩ := exists_edge_over_of_fibration ((MonoidalClosed.pre i).app K) (funVertex f)
    (y := funVertex g) (by rw [pre_app_funVertex]; exact homotopyEdge H)
  obtain ⟨l, rfl⟩ := funVertex_surjective w
  exact ⟨l, funVertex_injective (by rw [← pre_app_funVertex]; exact hw), ⟨homotopyOfFunEdge e⟩⟩

/-- The constant maps at the two ends of an edge are homotopic. -/
def constHomotopy {Z : SSet.{u}} {a b : K _⦋0⦌} (e : Edge a b) :
    Homotopy (const a : Z ⟶ K) (const b) where
  h := snd Z Δ[1] ≫ yonedaEquiv.symm e.edge
  h₀ := by
    rw [ι₀_snd_assoc, const_comp]
    exact congrArg const (Edge.yonedaEquiv_symm_app_zero e)
  h₁ := by
    rw [ι₁_snd_assoc, const_comp]
    exact congrArg const (Edge.yonedaEquiv_symm_app_one e)
  rel := by
    ext n ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- The contraction of a simplex onto its first vertex. -/
def simplexFromFirst (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) where
  app m := ↾fun z => stdSimplex.objMk
    ⟨fun i => if stdSimplex.asOrderHom z.2 i = 0 then 0 else stdSimplex.asOrderHom z.1 i,
      fun i j hij => by
        rcases eq_or_ne (stdSimplex.asOrderHom z.2 i) 0 with hi | hi
        · simp only [hi, if_true]
          exact Fin.zero_le _
        · have hj : stdSimplex.asOrderHom z.2 j ≠ 0 := fun h => hi (le_antisymm
            (((stdSimplex.asOrderHom z.2).monotone hij).trans h.le) (Fin.zero_le _))
          simp only [hi, hj, if_false]
          exact (stdSimplex.asOrderHom z.1).monotone hij⟩
  naturality _ _ _ := rfl

/-- A map out of a simplex is homotopic to the constant map at its first vertex. -/
def firstVertexHomotopy {n : ℕ} (f : Δ[n] ⟶ K) :
    Homotopy (const (f.app _ (stdSimplex.obj₀Equiv.symm 0))) f where
  h := simplexFromFirst n ≫ f
  h₀ := by
    have h : (ι₀ ≫ simplexFromFirst n : Δ[n] ⟶ Δ[n]) = const (stdSimplex.obj₀Equiv.symm 0) := by
      ext m z
      refine stdSimplex.ext _ _ fun i => ?_
      change (if (0 : Fin 2) = 0 then (0 : Fin (n + 1)) else stdSimplex.asOrderHom z i) = 0
      exact if_pos rfl
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) h).trans (const_comp _ _))
  h₁ := by
    have h : (ι₁ ≫ simplexFromFirst n : Δ[n] ⟶ Δ[n]) = 𝟙 _ := by
      ext m z
      refine stdSimplex.ext _ _ fun i => ?_
      change (if (1 : Fin 2) = 0 then (0 : Fin (n + 1)) else stdSimplex.asOrderHom z i) = _
      exact if_neg one_ne_zero
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) h).trans (Category.id_comp _))
  rel := by
    ext m ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- Homotopies at the two ends give a homotopy on `∂Δ[1] ⊗ Z`. -/
def endsHomotopy {Z : SSet.{u}} {f₀ g₀ f₁ g₁ : Z ⟶ K} (H₀ : Homotopy f₀ g₀)
    (H₁ : Homotopy f₁ g₁) : Homotopy (ends f₀ f₁) (ends g₀ g₁) where
  h := (α_ _ _ _).hom ≫ ends H₀.h H₁.h
  h₀ := by
    ext m ⟨t, z⟩
    exact if_congr Iff.rfl (congrArg (fun φ => φ.app m z) H₀.h₀)
      (congrArg (fun φ => φ.app m z) H₁.h₀)
  h₁ := by
    ext m ⟨t, z⟩
    exact if_congr Iff.rfl (congrArg (fun φ => φ.app m z) H₀.h₁)
      (congrArg (fun φ => φ.app m z) H₁.h₁)
  rel := by
    ext m ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- A map on `∂Δ[1] ⊗ Z ∪ Δ[1] ⊗ B` with constant ends has constant ends on `Δ[1] ⊗ B`. -/
theorem cylinder_end {v : K _⦋0⦌} {Z : SSet.{u}} {B : Z.Subcomplex}
    (b : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd B : SSet.{u}) ⟶ K)
    (hb : Subcomplex.unionProd.ι₂ _ _ ≫ b = ends (const v) (const v)) (i : Fin 2) :
    lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (B : SSet.{u})) ≫
      Subcomplex.unionProd.ι₁ _ B ≫ b = const v := by
  ext m z
  have h := congrArg (fun φ => φ.app m ((⟨(const (stdSimplex.obj₀Equiv.symm i) :
      (B : SSet.{u}) ⟶ Δ[1]).app m z, fun h => by
    obtain ⟨l, hl⟩ := h (1 - i)
    exact absurd (show i = 1 - i from hl) (by omega)⟩ : (∂Δ[1] : SSet.{u}).obj m), z.1)) hb
  refine Eq.trans h ?_
  change (if _ then (const v : Z ⟶ K).app m z.1 else (const v : Z ⟶ K).app m z.1) = _
  exact ite_self _

/-- The cylinder of a map to the loop space has constant ends. -/
theorem ends_of_homSpaceCylinder {v : K _⦋0⦌} {Z : SSet.{u}} (l : Z ⟶ homSpace K v v) :
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Z ≫ homSpaceCylinder l =
      ends (const v) (const v) := by
  ext m ⟨t, z⟩
  obtain ⟨i, hi⟩ := exists_boundary_eq t
  change (homSpaceCylinder l).app m (t.1, z) =
    if _ then (const v : Z ⟶ K).app m z else (const v : Z ⟶ K).app m z
  rw [ite_self, eq_const_app t.1 i hi z]
  fin_cases i
  · exact congrArg (fun φ => φ.app m z) (lift_const_zero_homSpaceCylinder l)
  · exact congrArg (fun φ => φ.app m z) (lift_const_one_homSpaceCylinder l)

/-- If the spheres of dimension `n` in the loop space at `v` fill, two `n`-simplices with one
boundary, both in the component of `v`, are homotopic relative to the boundary. -/
theorem exists_relative_homotopy [KanComplex K] {n : ℕ} {v : K _⦋0⦌}
    (hΩ : ∀ k : (∂Δ[n] : SSet.{u}) ⟶ homSpace K v v, ∃ l : Δ[n] ⟶ homSpace K v v,
      ∂Δ[n].ι ≫ l = k)
    (f₀ f₁ : Δ[n] ⟶ K) (h : ∂Δ[n].ι ≫ f₀ = ∂Δ[n].ι ≫ f₁)
    (h₀ : π₀.mk (f₀.app _ (stdSimplex.obj₀Equiv.symm 0)) = π₀.mk v)
    (h₁ : π₀.mk (f₁.app _ (stdSimplex.obj₀Equiv.symm 0)) = π₀.mk v) :
    ∃ Φ : Δ[1] ⊗ Δ[n] ⟶ K, (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Δ[n] ≫ Φ = ends f₀ f₁ ∧
      Δ[1] ◁ ∂Δ[n].ι ≫ Φ = snd _ _ ≫ ∂Δ[n].ι ≫ f₀ := by
  let U := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd ∂Δ[n]
  let b : (U : SSet.{u}) ⟶ K := (Subcomplex.unionProd.isPushout _ ∂Δ[n]).desc
    (snd _ _ ≫ ∂Δ[n].ι ≫ f₀) (ends f₀ f₁) (by
      ext m ⟨t, z⟩
      change (∂Δ[n].ι ≫ f₀).app m z = if _ then f₀.app m z.1 else f₁.app m z.1
      split_ifs
      · rfl
      · exact congrArg (fun φ => φ.app m z) h)
  have hb₁ : Subcomplex.unionProd.ι₁ _ _ ≫ b = snd _ _ ≫ ∂Δ[n].ι ≫ f₀ := IsPushout.inl_desc _ _ _ _
  have hb₂ : Subcomplex.unionProd.ι₂ _ _ ≫ b = ends f₀ f₁ := IsPushout.inr_desc _ _ _ _
  have : Mono (Subcomplex.unionProd.ι₂ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) ∂Δ[n]) := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun m => ?_
    rw [mono_iff_injective]
    rintro ⟨t, z⟩ ⟨t', z'⟩ h
    have h' := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (congrArg Prod.snd h' :)
  obtain ⟨e₀⟩ := nonempty_edge_of_π₀_eq h₀
  obtain ⟨e₁⟩ := nonempty_edge_of_π₀_eq h₁
  obtain ⟨H₀⟩ := homotopy_trans (homotopy_symm ⟨firstVertexHomotopy f₀⟩) ⟨constHomotopy e₀⟩
  obtain ⟨H₁⟩ := homotopy_trans (homotopy_symm ⟨firstVertexHomotopy f₁⟩) ⟨constHomotopy e₁⟩
  obtain ⟨b', hb', ⟨H⟩⟩ := exists_homotopy_extension_of_mono
    (Subcomplex.unionProd.ι₂ _ _) b (g := ends (const v) (const v))
    (by rw [hb₂]; exact endsHomotopy H₀ H₁)
  obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq (x := v) (y := v)
    (Subcomplex.unionProd.ι₁ _ ∂Δ[n] ≫ b')
    (cylinder_end b' hb' 0) (cylinder_end b' hb' 1)
  obtain ⟨l, hl⟩ := hΩ k
  have hbl : b' = U.ι ≫ homSpaceCylinder l := by
    apply (Subcomplex.unionProd.isPushout _ ∂Δ[n]).hom_ext
    · rw [Subcomplex.unionProd.ι₁_ι_assoc, ← homSpaceCylinder_comp, hl, hk]
    · rw [hb', Subcomplex.unionProd.ι₂_ι_assoc, ends_of_homSpaceCylinder]
  obtain ⟨Φ, hΦ⟩ := (exists_extension_iff_of_homotopy U.ι H).2 ⟨_, hbl.symm⟩
  refine ⟨Φ, ?_, ?_⟩
  · rw [← hb₂, ← hΦ, Subcomplex.unionProd.ι₂_ι_assoc]
  · rw [← hb₁, ← hΦ, Subcomplex.unionProd.ι₁_ι_assoc]

/-- The composite of a vertex of a face with the first face. -/
theorem asOrderHom_δ_zero {n : ℕ} {m : SimplexCategoryᵒᵖ} (b : (Δ[n] : SSet.{u}).obj m)
    (i : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin (n + 2))).app m b) i =
      (stdSimplex.asOrderHom b i).succ :=
  Fin.succAbove_zero_apply _

/-- The value of the first degeneracy at a vertex. -/
theorem asOrderHom_σ_zero {n : ℕ} {m : SimplexCategoryᵒᵖ} (a : (Δ[n + 1] : SSet.{u}).obj m)
    (i : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom ((SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin (n + 1)))).app m a)
      i =
      Fin.predAbove 0 (stdSimplex.asOrderHom a i) :=
  rfl

/-- The first face of a simplex of the boundary lies in the first horn. -/
theorem δ_zero_mem_horn {n : ℕ} {m : SimplexCategoryᵒᵖ} (b : (∂Δ[n] : SSet.{u}).obj m) :
    (stdSimplex.δ (0 : Fin (n + 2))).app m b.1 ∈
      (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m := by
  intro h
  refine b.2 fun j => ?_
  rcases Set.eq_univ_iff_forall.1 h j.succ with ⟨i, hi⟩ | h0
  · exact ⟨i, Fin.succ_injective _ ((asOrderHom_δ_zero b.1 i).symm.trans hi)⟩
  · exact absurd h0 (Fin.succ_ne_zero _)

/-- A simplex of the boundary outside the first horn lies on the first face. -/
theorem asOrderHom_ne_zero_of_notMem_horn {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (a : (∂Δ[n + 1] : SSet.{u}).obj m)
    (ha : a.1 ∉ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m)
    (i : Fin (m.unop.len + 1)) : stdSimplex.asOrderHom a.1 i ≠ 0 := by
  intro hi
  refine a.2 fun j => ?_
  rcases Set.eq_univ_iff_forall.1 (not_not.1 ha) j with ⟨l, hl⟩ | h0
  · exact ⟨l, hl⟩
  · exact ⟨i, hi.trans (Set.mem_singleton_iff.1 h0).symm⟩

/-- A constant simplex of the interval is in its boundary. -/
theorem not_surjective_const {m : SimplexCategoryᵒᵖ} {W : SSet.{u}} {w : W.obj m} (i : Fin 2) :
    ¬ Function.Surjective (stdSimplex.asOrderHom
      ((const (stdSimplex.obj₀Equiv.symm i) : W ⟶ Δ[1]).app m w)) := fun h => by
  obtain ⟨l, hl⟩ := h (1 - i)
  exact absurd (show i = 1 - i from hl) (by omega)

/-- A simplex of the boundary outside the first horn is the first face of its degeneracy. -/
theorem δ_zero_σ_zero_eq {n : ℕ} {m : SimplexCategoryᵒᵖ} (a : (∂Δ[n + 1] : SSet.{u}).obj m)
    (ha : a.1 ∉ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m) :
    (stdSimplex.δ (0 : Fin (n + 2))).app m
      ((SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin (n + 1)))).app m a.1) = a.1 :=
  stdSimplex.ext _ _ fun i => by
    obtain ⟨c, hc⟩ := Fin.exists_succ_eq_of_ne_zero (asOrderHom_ne_zero_of_notMem_horn a ha i)
    exact ((asOrderHom_δ_zero _ i).trans (congrArg Fin.succ ((asOrderHom_σ_zero a.1 i).trans
      ((congrArg (Fin.predAbove 0) hc.symm).trans Fin.predAbove_zero_succ)))).trans hc

open Classical in
/-- Maps on the first horn and on the first face that agree on the boundary of the face give a
map on the boundary of the simplex. -/
def glueFirstFace {n : ℕ} {Z : SSet.{u}} (P : (Λ[n + 1, 0] : SSet.{u}) ⊗ Z ⟶ K)
    (Q : Δ[n] ⊗ Z ⟶ K)
    (h : ∀ (m : SimplexCategoryᵒᵖ) (b : (∂Δ[n] : SSet.{u}).obj m) (z : Z.obj m),
      P.app m (⟨_, δ_zero_mem_horn b⟩, z) = Q.app m (b.1, z)) :
    (∂Δ[n + 1] : SSet.{u}) ⊗ Z ⟶ K where
  app m := ↾fun w =>
    if ha : w.1.1 ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m then
      P.app m (⟨w.1.1, ha⟩, w.2)
    else Q.app m ((SSet.stdSimplex.{u}.map (SimplexCategory.σ 0)).app m w.1.1, w.2)
  naturality m m' θ := by
    ext ⟨a, z⟩
    change dite _ _ _ = K.map θ (dite _ _ _)
    by_cases ha : a.1 ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m
    · refine (dif_pos ((Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).map θ ha)).trans
        (Eq.trans ?_ (congrArg (K.map θ) (dif_pos ha).symm))
      exact NatTrans.naturality_apply P θ
        (show ((Λ[n + 1, 0] : SSet.{u}) ⊗ Z).obj m from
          ((⟨a.1, ha⟩ : (Λ[n + 1, 0] : SSet.{u}).obj m), z))
    · conv_rhs => arg 2; rw [dif_neg ha]
      refine Eq.trans ?_ (NatTrans.naturality_apply Q θ _)
      split_ifs with ha'
      · let a' : (∂Δ[n + 1] : SSet.{u}).obj m' := (∂Δ[n + 1] : SSet.{u}).map θ a
        let b : (Δ[n] : SSet.{u}).obj m' :=
          (SSet.stdSimplex.{u}.map (SimplexCategory.σ 0)).app m' a'.1
        have hne : ∀ i, stdSimplex.asOrderHom a'.1 i ≠ 0 := fun i =>
          asOrderHom_ne_zero_of_notMem_horn a ha _
        have hc : ∀ i, (stdSimplex.asOrderHom b i).succ = stdSimplex.asOrderHom a'.1 i :=
            fun i => by
          obtain ⟨c, hc⟩ := Fin.exists_succ_eq_of_ne_zero (hne i)
          refine (congrArg Fin.succ ((asOrderHom_σ_zero a'.1 i).trans
            ((congrArg (Fin.predAbove 0) hc.symm).trans Fin.predAbove_zero_succ))).trans hc
        have hb : b ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m' := by
          intro hb
          refine ha' (Set.eq_univ_iff_forall.2 fun j => ?_)
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · exact Or.inr rfl
          · obtain ⟨i, hi⟩ := hb j
            exact Or.inl ⟨i, (hc i).symm.trans (congrArg Fin.succ hi)⟩
        have e : (stdSimplex.δ (0 : Fin (n + 2))).app m' b = a'.1 := stdSimplex.ext _ _ fun i =>
          (asOrderHom_δ_zero b i).trans (hc i)
        exact ((congrArg (fun t => P.app m' (t, Z.map θ z)) (Subtype.ext e.symm)).trans
          (h m' ⟨b, hb⟩ (Z.map θ z))).trans rfl
      · rfl

/-- The glued map on the first horn. -/
theorem glueFirstFace_horn {n : ℕ} {Z : SSet.{u}} (P : (Λ[n + 1, 0] : SSet.{u}) ⊗ Z ⟶ K)
    (Q : Δ[n] ⊗ Z ⟶ K) (h) {m : SimplexCategoryᵒᵖ} (a : (∂Δ[n + 1] : SSet.{u}).obj m)
    (ha : a.1 ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m) (z : Z.obj m) :
    (glueFirstFace P Q h).app m (a, z) = P.app m (⟨a.1, ha⟩, z) :=
  dif_pos ha

/-- The glued map off the first horn. -/
theorem glueFirstFace_face {n : ℕ} {Z : SSet.{u}} (P : (Λ[n + 1, 0] : SSet.{u}) ⊗ Z ⟶ K)
    (Q : Δ[n] ⊗ Z ⟶ K) (h) {m : SimplexCategoryᵒᵖ} (a : (∂Δ[n + 1] : SSet.{u}).obj m)
    (ha : a.1 ∉ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m) (z : Z.obj m) :
    (glueFirstFace P Q h).app m (a, z) =
      Q.app m ((SSet.stdSimplex.{u}.map (SimplexCategory.σ 0)).app m a.1, z) :=
  dif_neg ha

/-- If the spheres of dimension `n + 1` of the loop space at `v` fill, so do the spheres of
dimension `n + 2` with vertices in the component of `v`. -/
theorem exists_filler_succ [KanComplex K] {n : ℕ} {v : K _⦋0⦌}
    (hΩ : ∀ k : (∂Δ[n + 1] : SSet.{u}) ⟶ homSpace K v v, ∃ l : Δ[n + 1] ⟶ homSpace K v v,
      ∂Δ[n + 1].ι ≫ l = k)
    (s : (∂Δ[n + 2] : SSet.{u}) ⟶ K) (hs : ∀ w, π₀.mk (s.app _ w) = π₀.mk v) :
    ∃ τ : Δ[n + 2] ⟶ K, ∂Δ[n + 2].ι ≫ τ = s := by
  have hle : (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex) ≤ ∂Δ[n + 2] := fun m a ha h =>
    ha (Set.eq_univ_iff_forall.2 fun j => Or.inl (h j))
  obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (Subcomplex.homOfLE hle ≫ s)
  let f₀ : Δ[n + 1] ⟶ K := stdSimplex.δ 0 ≫ τ
  let f₁ : Δ[n + 1] ⟶ K := boundary.ι 0 ≫ s
  have hτ' : ∀ (m : SimplexCategoryᵒᵖ) (b : (∂Δ[n + 1] : SSet.{u}).obj m),
      s.app m ⟨_, hle _ (δ_zero_mem_horn b)⟩ = f₀.app m b.1 := fun m b =>
    congrArg (fun φ => φ.app m (⟨_, δ_zero_mem_horn b⟩ : (Λ[n + 2, 0] : SSet.{u}).obj m)) hτ
  have hf : ∂Δ[n + 1].ι ≫ f₀ = ∂Δ[n + 1].ι ≫ f₁ := by
    ext m b
    exact (hτ' m b).symm.trans rfl
  let z₀ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 0, fun h => by
    obtain ⟨i, hi⟩ := h 1
    exact absurd hi (by change (0 : Fin (n + 2)) ≠ 1; simp)⟩
  have h₁ : π₀.mk (f₁.app _ (stdSimplex.obj₀Equiv.symm 0)) = π₀.mk v := hs _
  have h₀ : π₀.mk (f₀.app _ (stdSimplex.obj₀Equiv.symm 0)) = π₀.mk v :=
    (congrArg π₀.mk (congrArg (fun φ => φ.app _ z₀) hf)).trans h₁
  obtain ⟨Φ, hΦe, hΦs⟩ := exists_relative_homotopy hΩ f₀ f₁ hf h₀ h₁
  let G : (∂Δ[n + 2] : SSet.{u}) ⊗ Δ[1] ⟶ K :=
    glueFirstFace (fst _ _ ≫ Subcomplex.homOfLE hle ≫ s) (lift (snd _ _) (fst _ _) ≫ Φ)
      fun m b z => (hτ' m b).trans (congrArg (fun φ => φ.app m (z, b)) hΦs).symm
  refine (exists_extension_iff_of_homotopy (f := ∂Δ[n + 2].ι ≫ τ) ∂Δ[n + 2].ι
    ({ h := G, h₀ := ?_, h₁ := ?_, rel := ?_ } : Homotopy (∂Δ[n + 2].ι ≫ τ) s)).1 ⟨τ, rfl⟩
  · ext m a
    change G.app m (a, (const (stdSimplex.obj₀Equiv.symm 0) : _ ⟶ Δ[1]).app m a) = τ.app m a.1
    by_cases ha : a.1 ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj m
    · exact (glueFirstFace_horn _ _ _ a ha _).trans
        (congrArg (fun φ => φ.app m ⟨a.1, ha⟩) hτ)
    · refine (glueFirstFace_face _ _ _ a ha _).trans ?_
      let b := (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin (n + 2)))).app m a.1
      refine (congrArg (fun φ => φ.app m ((⟨(const (stdSimplex.obj₀Equiv.symm 0) :
        (∂Δ[n + 2] : SSet.{u}) ⟶ Δ[1]).app m a, not_surjective_const 0⟩ :
          (∂Δ[1] : SSet.{u}).obj m), b)) hΦe).trans ?_
      change (if (0 : Fin 2) = 0 then f₀.app m b else f₁.app m b) = _
      exact (if_pos rfl).trans (congrArg (τ.app m) (δ_zero_σ_zero_eq a ha))
  · ext m a
    change G.app m (a, (const (stdSimplex.obj₀Equiv.symm 1) : _ ⟶ Δ[1]).app m a) = s.app m a
    by_cases ha : a.1 ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj m
    · exact glueFirstFace_horn _ _ _ a ha _
    · refine (glueFirstFace_face _ _ _ a ha _).trans ?_
      let b := (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin (n + 2)))).app m a.1
      refine (congrArg (fun φ => φ.app m ((⟨(const (stdSimplex.obj₀Equiv.symm 1) :
        (∂Δ[n + 2] : SSet.{u}) ⟶ Δ[1]).app m a, not_surjective_const 1⟩ :
          (∂Δ[1] : SSet.{u}).obj m), b)) hΦe).trans ?_
      change (if (1 : Fin 2) = 0 then f₀.app m b else f₁.app m b) = _
      refine (if_neg one_ne_zero).trans (congrArg (s.app m) ?_)
      exact Subtype.ext (δ_zero_σ_zero_eq a ha)
  · ext m ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- A vertex of the interval is in its boundary. -/
theorem not_surjective_vertex (i : Fin 2) : ¬ Function.Surjective
    (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.{u}.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)) :=
  fun h => by
  obtain ⟨l, hl⟩ := h (1 - i)
  exact absurd (show i = 1 - i from hl) (by omega)

/-- A map on the boundary of an interval extends exactly when an edge joins its values. -/
theorem exists_filler_one (s : (∂Δ[1] : SSet.{u}) ⟶ K)
    (e : Edge (s.app _ ⟨stdSimplex.obj₀Equiv.symm 0, not_surjective_vertex 0⟩)
      (s.app _ ⟨stdSimplex.obj₀Equiv.symm 1, not_surjective_vertex 1⟩)) :
    ∃ τ : Δ[1] ⟶ K, ∂Δ[1].ι ≫ τ = s := by
  refine ⟨yonedaEquiv.symm e.edge, boundary.hom_ext fun i => yonedaEquiv.injective ?_⟩
  rw [← Category.assoc, boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
  fin_cases i
  · refine e.tgt_eq.trans (congrArg (s.app _) ?_)
    exact Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  · refine e.src_eq.trans (congrArg (s.app _) ?_)
    exact Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)

/-- The loop spaces of a loop space are those of the space, one step further. -/
theorem iteratedLoopSpace_succ (X : PointedSSet.{u}) (n : ℕ) :
    PointedSSet.iteratedLoopSpace X (n + 1) =
      PointedSSet.iteratedLoopSpace (PointedSSet.loopSpace X) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg PointedSSet.loopSpace ih

/-- A Kan complex with vanishing homotopy groups of positive degree at `v` fills every sphere
with vertices in the component of `v`. -/
theorem exists_filler_of_subsingleton_homotopyGroup (n : ℕ) [KanComplex K] (v : K _⦋0⦌)
    (hπ : ∀ m : ℕ, Subsingleton
      (PointedSSet.homotopyGroup (Under.mk (K.unitHomEquiv.symm v)) (m + 1)).X)
    (s : (∂Δ[n + 1] : SSet.{u}) ⟶ K) (hs : ∀ w, π₀.mk (s.app _ w) = π₀.mk v) :
    ∃ τ : Δ[n + 1] ⟶ K, ∂Δ[n + 1].ι ≫ τ = s := by
  induction n generalizing K with
  | zero => exact exists_filler_one s (nonempty_edge_of_π₀_eq ((hs _).trans (hs _).symm)).some
  | succ n ih =>
    refine exists_filler_succ (v := v) ?_ s hs
    have hv : K.unitHomEquiv (K.unitHomEquiv.symm v) = v := Equiv.apply_symm_apply _ _
    let X : PointedSSet.{u} := Under.mk (K.unitHomEquiv.symm v)
    let v' : K _⦋0⦌ := K.unitHomEquiv (K.unitHomEquiv.symm v)
    rw [← hv]
    have := kanComplex_homSpace_of_quasicategory v' v'
    let w : (homSpace K v' v') _⦋0⦌ :=
      (homSpace K v' v').unitHomEquiv (PointedSSet.loopSpace X).hom
    have hconn : ∀ a, π₀.mk a = π₀.mk w := fun a =>
      @Subsingleton.elim _ (hπ 0 : Subsingleton (π₀ (homSpace K v' v'))) _ _
    intro k
    refine ih w (fun m => ?_) k fun a => hconn _
    rw [show Under.mk ((homSpace K v' v').unitHomEquiv.symm w) = PointedSSet.loopSpace X from
      congrArg Under.mk (Equiv.symm_apply_apply _ _)]
    have h := hπ (m + 1)
    unfold PointedSSet.homotopyGroup at h ⊢
    rw [iteratedLoopSpace_succ] at h
    exact h

/-- Spheres of a loop space at `v` fill if the spheres in the component of `v` do. -/
theorem exists_filler_homSpace_of_fillers [KanComplex K] (v : K _⦋0⦌)
    (h : ∀ (n : ℕ) (s : (∂Δ[n + 1] : SSet.{u}) ⟶ K), (∀ w, π₀.mk (s.app _ w) = π₀.mk v) →
      ∃ τ : Δ[n + 1] ⟶ K, ∂Δ[n + 1].ι ≫ τ = s)
    (m : ℕ) (k : (∂Δ[m + 1] : SSet.{u}) ⟶ homSpace K v v) :
    ∃ l : Δ[m + 1] ⟶ homSpace K v v, ∂Δ[m + 1].ι ≫ l = k := by
  let U := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd ∂Δ[m + 1]
  have hmem : ∀ w : (Δ[1] ⊗ Δ[m + 1] : SSet.{u}) _⦋0⦌,
      w.1 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ := fun w hw => by
    obtain ⟨a, ha⟩ := hw 0
    obtain ⟨b, hb⟩ := hw 1
    have e : b = a := Fin.ext (by have := a.isLt; have := b.isLt; simp at *)
    rw [e] at hb
    exact zero_ne_one (ha.symm.trans hb)
  have hU : ∀ w, w ∈ U.obj (op ⦋0⦌) := fun w => Or.inr ⟨hmem w, Set.mem_univ _⟩
  have hval : ∀ w, (withEnds ∂Δ[m + 1] k).app _ ⟨w, hU w⟩ = v := fun w => by
    have e : (⟨w, hU w⟩ : (U : SSet.{u}) _⦋0⦌) = (Subcomplex.unionProd.ι₂ _ ∂Δ[m + 1]).app _
        ((⟨w.1, hmem w⟩ : (∂Δ[1] : SSet.{u}) _⦋0⦌), w.2) := rfl
    have h' : Subcomplex.unionProd.ι₂ _ ∂Δ[m + 1] ≫ withEnds ∂Δ[m + 1] k =
        ends (const v) (const v) := IsPushout.inr_desc _ _ _ _
    rw [e]
    refine (congrArg (fun φ => φ.app _ ((⟨w.1, hmem w⟩ : (∂Δ[1] : SSet.{u}) _⦋0⦌), w.2)) h').trans
      ((ite_self _).trans ?_)
    exact const_app_vertex v _
  obtain ⟨F, hF, -⟩ := EdgeExtension.exists_lift_of_boundaries (toUnit K) hU (withEnds _ k)
    (toUnit _)
    (toUnit_unique _ _) fun n b _ _ a _ ha => by
      obtain ⟨τ, hτ⟩ := h n a fun w => by
        obtain ⟨i, rfl⟩ : ∃ i, InfinityCat.boundaryVertex n i = w :=
          ⟨stdSimplex.asOrderHom w.1 0, Subtype.ext (stdSimplex.ext _ _ fun j => by
            fin_cases j; rfl)⟩
        exact congrArg π₀.mk ((ha i).trans (hval _))
      exact ⟨τ, hτ, toUnit_unique _ _⟩
  exact exists_extension_of_extension _ k F hF

/-- If all spheres with vertices in the component of `v` fill, the homotopy groups of positive
degree at `v` vanish. -/
theorem subsingleton_homotopyGroup_of_fillers (n : ℕ) [KanComplex K] (v : K _⦋0⦌)
    (h : ∀ (m : ℕ) (s : (∂Δ[m + 1] : SSet.{u}) ⟶ K), (∀ w, π₀.mk (s.app _ w) = π₀.mk v) →
      ∃ τ : Δ[m + 1] ⟶ K, ∂Δ[m + 1].ι ≫ τ = s) :
    Subsingleton (PointedSSet.homotopyGroup (Under.mk (K.unitHomEquiv.symm v)) (n + 1)).X := by
  induction n generalizing K with
  | zero =>
    let v' : K _⦋0⦌ := K.unitHomEquiv (K.unitHomEquiv.symm v)
    have hv : v' = v := Equiv.apply_symm_apply _ _
    refine (?_ : Subsingleton (π₀ (homSpace K v' v')))
    rw [hv]
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := π₀.mk_surjective b
    obtain ⟨τ, hτ⟩ := exists_filler_homSpace_of_fillers v h 0
      (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ ends (const (X := Δ[0]) a) (const b))
    refine π₀.sound (Edge.mk (yonedaEquiv τ) ?_ ?_)
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg (fun φ => yonedaEquiv (boundary.ι 1 ≫ φ)) hτ).trans ?_
      change (if (0 : Fin 2) = 0 then 
          (const a : Δ[0] ⟶ homSpace K v v).app _ (stdSimplex.obj₀Equiv.symm 0)
        else (const b : Δ[0] ⟶ homSpace K v v).app _ (stdSimplex.obj₀Equiv.symm 0)) = _
      exact (if_pos rfl).trans (const_app_vertex a (stdSimplex.obj₀Equiv.symm 0))
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg (fun φ => yonedaEquiv (boundary.ι 0 ≫ φ)) hτ).trans ?_
      change (if (1 : Fin 2) = 0 then 
          (const a : Δ[0] ⟶ homSpace K v v).app _ (stdSimplex.obj₀Equiv.symm 0)
        else (const b : Δ[0] ⟶ homSpace K v v).app _ (stdSimplex.obj₀Equiv.symm 0)) = _
      exact (if_neg one_ne_zero).trans (const_app_vertex b (stdSimplex.obj₀Equiv.symm 0))
  | succ n ih =>
    let X : PointedSSet.{u} := Under.mk (K.unitHomEquiv.symm v)
    let v' : K _⦋0⦌ := K.unitHomEquiv (K.unitHomEquiv.symm v)
    have hv : v' = v := Equiv.apply_symm_apply _ _
    have := kanComplex_homSpace_of_quasicategory v' v'
    let w : (homSpace K v' v') _⦋0⦌ :=
      (homSpace K v' v').unitHomEquiv (PointedSSet.loopSpace X).hom
    have h' := ih w fun m s _ =>
      exists_filler_homSpace_of_fillers v' (hv.symm ▸ h) m s
    rw [show Under.mk ((homSpace K v' v').unitHomEquiv.symm w) = PointedSSet.loopSpace X from
      congrArg Under.mk (Equiv.symm_apply_apply _ _)] at h'
    unfold PointedSSet.homotopyGroup at h' ⊢
    rw [iteratedLoopSpace_succ]
    exact h'

end SSet

end
