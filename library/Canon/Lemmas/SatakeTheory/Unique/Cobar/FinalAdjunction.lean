import Canon.Lemmas.InfinityCat.RelativeAdjoint.Triangles
import Canon.Lemmas.InfinityCat.RelativeCylinderLift
import Canon.Lemmas.SatakeTheory.Unique.Cobar.FamilyAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Adjunctions of families from final arrows, with a common part

Let `F : R ⟶ T` be a map of families over `N` and `B` a common part of `R` and `T`.  If every object
`y` of `T` has a vertical arrow `F x ⟶ y` that is final over `y`, and the identities of the values
on `B` are such arrows, then `F` has a right adjoint over `N` that is the identity on `B`
(compare Lurie, *Higher algebra*, Proposition 7.3.2.6).

## Main definitions and results

* `SatakeTheory.identityArrows`: the identities of the values of a map, as vertical arrows.
* `SatakeTheory.trivialFibrations_isFinalOver`: final vertices form a trivial fibration.
* `SatakeTheory.FamilyAdjunction.exists_of_final`: the adjunction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.vertArrows

noncomputable section

namespace SatakeTheory

section

variable {M N S Z : SSet.{u}}

/-- If every vertex of the base is below a vertex that is final over the base, then the vertices
that are final over the base form a trivial fibration. -/
theorem trivialFibrations_isFinalOver {π : Z ⟶ S}
    (h : ∀ s, ∃ z, π.app _ z = s ∧ IsFinalOver π z) :
    trivialFibrations ((fullSubcomplex Z {z | IsFinalOver π z}).ι ≫ π) := by
  unfold trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  obtain _ | n := n
  · obtain ⟨z, hz, hfin⟩ := h (SSet.yonedaEquiv g)
    refine ⟨⟨{ l := SSet.const ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hfin⟩
               fac_left := by ext
               fac_right := ?_ }⟩⟩
    exact (const_comp _ _).trans ((congrArg SSet.const hz).trans
      ((SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)))
  · obtain ⟨l, hl, hlπ⟩ := (vertex_mem_fullSubcomplex_iff _).1
      (f.app _ (boundaryVertex n (Fin.last (n + 1)))).2 n (f ≫ Subcomplex.ι _) g
      (by rw [Category.assoc, sq.w]) rfl
    have hr : Subcomplex.range l ≤ fullSubcomplex Z {z | IsFinalOver π z} :=
      range_le_fullSubcomplex _ fun y => by
        have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
          rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
          exact Set.mem_univ _
        have e := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ Z => φ.app _ ⟨y, hy⟩) hl
        have e' : l.app _ y = (f.app _ ⟨y, hy⟩).1 := e
        rw [e']
        exact (vertex_mem_fullSubcomplex_iff _).1 (f.app _ ⟨y, hy⟩).2
    exact ⟨⟨{ l := Subcomplex.lift l hr
              fac_left := (cancel_mono (Subcomplex.ι _)).1 (by
                rw [Category.assoc, Subcomplex.lift_ι, hl])
              fac_right := by rw [Subcomplex.lift_ι_assoc, hlπ] }⟩⟩

variable (q : N ⟶ S) (F : M ⟶ N)

/-- **The identities of the values of a map**, as vertical arrows. -/
def identityArrows : M ⟶ vertArrows q F (𝟙 N) :=
  (exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N) (𝟙 M) F (snd _ _ ≫ F) (by simp) (by simp)
    (by simp)).choose

theorem identityArrows_π₀ : identityArrows q F ≫ π₀ q F (𝟙 N) = 𝟙 M :=
  (exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N) (𝟙 M) F (snd _ _ ≫ F) (by simp) (by simp)
    (by simp)).choose_spec.1

theorem identityArrows_π₁ : identityArrows q F ≫ π₁ q F (𝟙 N) = F :=
  (exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N) (𝟙 M) F (snd _ _ ≫ F) (by simp) (by simp)
    (by simp)).choose_spec.2.1

theorem arrow_identityArrows : arrow (identityArrows q F) = snd _ _ ≫ F :=
  (exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N) (𝟙 M) F (snd _ _ ≫ F) (by simp) (by simp)
    (by simp)).choose_spec.2.2

end

variable {B R T N : SSet.{u}} {i : B ⟶ R} {t : B ⟶ T} {p : R ⟶ N} {p' : T ⟶ N}

/-- In a quasicategory, two arrows have an identity as composite when a composite of them is one of
two identities. -/
theorem exists_triangle_id {Q : SSet.{u}} [Quasicategory Q] {x : Q _⦋0⦌} {a c : Q _⦋2⦌}
    (h₂ : Q.δ 2 c = Q.σ 0 x) (h₀ : Q.δ 0 c = Q.σ 0 x) (h : Q.δ 1 a = Q.δ 1 c) :
    ∃ d : Q _⦋2⦌, Q.δ 2 d = Q.δ 2 a ∧ Q.δ 1 d = Q.σ 0 x := by
  have e₁ : Q.δ 1 (Q.σ 0 x) = x := δ_comp_σ_succ_apply (0 : Fin 1) x
  have e₀ : Q.δ 0 (Q.σ 0 x) = x := δ_comp_σ_self_apply (0 : Fin 1) x
  have s₁ : ∀ s : Q _⦋2⦌, Q.δ 1 (Q.δ 2 s) = Q.δ 1 (Q.δ 1 s) := fun s =>
    δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) (by decide) s
  have s₀ : ∀ s : Q _⦋2⦌, Q.δ 0 (Q.δ 1 s) = Q.δ 0 (Q.δ 0 s) := fun s =>
    δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl s
  have s₂ : ∀ s : Q _⦋2⦌, Q.δ 0 (Q.δ 2 s) = Q.δ 1 (Q.δ 0 s) := fun s =>
    δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) s
  have w₁ : Q.δ 1 (Q.δ 1 a) = x := by rw [h, ← s₁, h₂, e₁]
  have w₀ : Q.δ 0 (Q.δ 1 a) = x := by rw [h, s₀, h₀, e₀]
  let u : Edge x (Q.δ 0 (Q.δ 2 a)) := Edge.mk (Q.δ 2 a) ((s₁ a).trans w₁) rfl
  let v : Edge (Q.δ 0 (Q.δ 2 a)) x := Edge.mk (Q.δ 0 a) (s₂ a).symm ((s₀ a).symm.trans w₀)
  let w : Edge x x := Edge.mk (Q.δ 1 a) w₁ w₀
  have A : Edge.CompStruct u v w := Edge.CompStruct.mk a rfl rfl rfl
  have C : Edge.CompStruct (Edge.id x) (Edge.id x) w := Edge.CompStruct.mk c h₂ h₀ h.symm
  obtain ⟨D⟩ : Nonempty (Edge.CompStruct u v (Edge.id x)) := by
    refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_
    exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨A⟩).trans
      (((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨C⟩).symm.trans
        ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)))
  exact ⟨D.simplex, D.d₂, D.d₁⟩

namespace MapsExtending

variable {A : SSet.{u}} {q : A ⟶ N} {j : B ⟶ A}

/-- A face of a family of triangles that is constant on `B`. -/
theorem δ_lift (P : R ⊗ Δ[2] ⟶ A) (hq : P ≫ q = fst _ _ ≫ p) (hj : i ▷ Δ[2] ≫ P = fst _ _ ≫ j)
    (l : Fin 3) : (MapsExtending i p q j).δ l (SSet.yonedaEquiv (lift P hq hj)) =
      edge (R ◁ stdSimplex.δ l ≫ P) (by rw [Category.assoc, hq, whiskerLeft_fst_assoc])
        (by rw [← whisker_exchange_assoc, hj, whiskerLeft_fst_assoc]) := by
  refine SSet.yonedaEquiv.symm.injective (hom_ext ?_)
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, edge, Equiv.symm_apply_apply,
    whiskerLeft_lift, MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_lift]

/-- The degenerate edge of a map. -/
theorem edge_eq_σ {Φ : R ⟶ A} (hΦ : Φ ≫ q = p) (hΦj : i ≫ Φ = j) {f : R ⊗ Δ[1] ⟶ A}
    (h : f = fst _ _ ≫ Φ) (hq : f ≫ q = fst _ _ ≫ p) (hj : i ▷ Δ[1] ≫ f = fst _ _ ≫ j) :
    edge f hq hj = (MapsExtending i p q j).σ 0 (vertex Φ hΦ hΦj) := by
  have e : lift f hq hj = SSet.const (vertex Φ hΦ hΦj) :=
    hom_ext ((whiskerLeft_lift _ _ _).trans (h.trans (whiskerLeft_const _ _ _).symm))
  rw [edge, e]
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (MapsExtending i p q j).map φ.op _)
    (Subsingleton.elim _ _)

end MapsExtending

namespace FamilyAdjunction

/-- **The adjunction from final arrows.**  The right adjoint is the source of a section of final
arrows. -/
theorem exists_of_final [Mono i] [Mono t] [InnerFibration p'] (F : R ⟶ T) (hF : F ≫ p' = p)
    (hB : i ≫ F = t)
    (hfin : ∀ y, ∃ z, (π₁ p' F (𝟙 T)).app _ z = y ∧ IsFinalOver (π₁ p' F (𝟙 T)) z)
    (hbase : ∀ b, IsFinalOver (π₁ p' F (𝟙 T)) ((i ≫ identityArrows p' F).app _ b)) :
    ∃ (adj : FamilyAdjunction i t p p') (σ : T ⟶ vertArrows p' F (𝟙 T)), adj.left = F ∧
      σ ≫ π₁ p' F (𝟙 T) = 𝟙 T ∧ σ ≫ π₀ p' F (𝟙 T) = adj.right ∧
        ∀ y, IsFinalOver (π₁ p' F (𝟙 T)) (σ.app _ y) := by
  let j := identityArrows p' F
  have hj₀ : j ≫ π₀ p' F (𝟙 T) = 𝟙 R := identityArrows_π₀ _ _
  have hj₁ : j ≫ π₁ p' F (𝟙 T) = F := identityArrows_π₁ _ _
  -- the section of final arrows
  obtain ⟨σ, hσt, hσ₁, hσf⟩ : ∃ σ : T ⟶ vertArrows p' F (𝟙 T), t ≫ σ = i ≫ j ∧
      σ ≫ π₁ p' F (𝟙 T) = 𝟙 T ∧ ∀ y, IsFinalOver (π₁ p' F (𝟙 T)) (σ.app _ y) := by
    have := trivialFibrations_isFinalOver hfin t (inferInstanceAs (Mono t))
    have sq : CommSq (Subcomplex.lift (i ≫ j) (range_le_fullSubcomplex _ hbase)) t
        ((fullSubcomplex _ {z | IsFinalOver (π₁ p' F (𝟙 T)) z}).ι ≫ π₁ p' F (𝟙 T)) (𝟙 T) := ⟨by
      rw [Subcomplex.lift_ι_assoc, Category.assoc, hj₁, hB, Category.comp_id]⟩
    refine ⟨sq.lift ≫ Subcomplex.ι _, ?_, ?_, fun y =>
      (vertex_mem_fullSubcomplex_iff _).1 (sq.lift.app _ y).2⟩
    · rw [← Category.assoc, sq.fac_left, Subcomplex.lift_ι]
    · rw [Category.assoc, sq.fac_right]
  -- the unit
  have hiS : (Subcomplex.range i).ι ≫ F ≫ σ = (Subcomplex.range i).ι ≫ j := by
    rw [← cancel_epi (Subcomplex.toRange i), Subcomplex.toRange_ι_assoc,
      Subcomplex.toRange_ι_assoc, reassoc_of% hB, hσt]
  obtain ⟨h, hhS, hh₀, hh₁, hhπ⟩ := IsFinalOver.exists_cylinder_lift (π := π₁ p' F (𝟙 T))
    (Subcomplex.range i) (fst _ _ ≫ (Subcomplex.range i).ι ≫ j) (g₀ := j) (g₁ := F ≫ σ)
    (ι₀_fst_assoc _ _) (by rw [ι₁_fst_assoc, hiS]) (fst _ _ ≫ F)
    (by rw [Category.assoc, Category.assoc, hj₁, whiskerRight_fst_assoc])
    (by rw [hj₁, ι₀_fst_assoc]) (by rw [Category.assoc, hσ₁, ι₁_fst_assoc, Category.comp_id])
    (fun k c _ => by rw [NatTrans.comp_app_apply]; exact hσf _)
  have hhi : i ▷ Δ[1] ≫ h = fst _ _ ≫ i ≫ j := by
    have e : Subcomplex.toRange i ▷ Δ[1] ≫ (Subcomplex.range i).ι ▷ Δ[1] = i ▷ Δ[1] := by
      rw [← comp_whiskerRight, Subcomplex.toRange_ι]
    rw [← e, Category.assoc, hhS, whiskerRight_fst_assoc, Subcomplex.toRange_ι_assoc]
  have hhq : h ≫ π₀ p' F (𝟙 T) ≫ F ≫ p' = fst _ _ ≫ p := by
    rw [← π₁_comp_proj, Category.id_comp, reassoc_of% hhπ, hF]
  -- the square of the unit, cut along its diagonal
  obtain ⟨a₁, a₀, b₁, b₀, d₁, d₀⟩ := δ_σ_comp.{u}
  have hPq : ∀ {n : ℕ} (f g : (Δ[n] : SSet.{u}) ⟶ Δ[1]),
      (pathMap R f g ≫ arrow h) ≫ p' = fst _ _ ≫ p := fun f g => by
    rw [Category.assoc, arrow_comp_proj, hhq, lift_snd_assoc, whiskerLeft_fst_assoc]
  have hPi : ∀ {n : ℕ} (f g : (Δ[n] : SSet.{u}) ⟶ Δ[1]),
      i ▷ Δ[n] ≫ pathMap R f g ≫ arrow h = fst _ _ ≫ t := fun {n} f g => by
    have e : i ▷ Δ[n] ≫ pathMap R f g = pathMap B f g ≫ (Δ[1] : SSet.{u}) ◁ i ▷ Δ[1] :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    rw [reassoc_of% e, ← arrow_comp, hhi, ← Category.assoc (fst _ _) i, arrow_comp,
      arrow_identityArrows, whiskerLeft_snd_assoc, lift_snd_assoc, Category.assoc, hB,
      whiskerLeft_fst_assoc]
  obtain ⟨d, hd₂, hd₁⟩ := exists_triangle_id (Q := MapsExtending i p p' t)
    (x := MapsExtending.vertex F hF hB)
    (a := SSet.yonedaEquiv (MapsExtending.lift _ (hPq (stdSimplex.σ 0) (stdSimplex.σ 1))
      (hPi (stdSimplex.σ 0) (stdSimplex.σ 1))))
    (c := SSet.yonedaEquiv (MapsExtending.lift _ (hPq (stdSimplex.σ 1) (stdSimplex.σ 0))
      (hPi (stdSimplex.σ 1) (stdSimplex.σ 0))))
    ((MapsExtending.δ_lift _ _ _ _).trans (MapsExtending.edge_eq_σ hF hB (by
      rw [← Category.assoc, whiskerLeft_pathMap, a₁, a₀, pathMap_const_zero, Category.assoc,
        ← arrow_comp, hh₀, arrow_identityArrows, lift_snd_assoc]) _ _))
    ((MapsExtending.δ_lift _ _ _ _).trans (MapsExtending.edge_eq_σ hF hB (by
      rw [← Category.assoc, whiskerLeft_pathMap, b₁, b₀, pathMap_const_left, endIncl_one_arrow,
        Category.comp_id, hhπ]) _ _))
    ((MapsExtending.δ_lift _ _ _ _).trans (Eq.trans (by
      simp only [← Category.assoc, whiskerLeft_pathMap, d₁, d₀])
      (MapsExtending.δ_lift _ _ _ _).symm))
  have hd : ∀ l, R ◁ stdSimplex.δ l ≫ R ◁ SSet.yonedaEquiv.symm d ≫ MapsExtending.family _ _ _ _ =
      R ◁ SSet.yonedaEquiv.symm ((MapsExtending i p p' t).δ l d) ≫ MapsExtending.family _ _ _ _ :=
    fun l => by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
  refine ⟨{
    left := F
    left_comp := hF
    comp_left := hB
    right := σ ≫ π₀ p' F (𝟙 T)
    right_comp := by rw [← hF]; exact source_comp_proj hσ₁
    comp_right := by rw [reassoc_of% hσt, hj₀, Category.comp_id]
    unit := h ≫ π₀ p' F (𝟙 T)
    unit_comp := by rw [Category.assoc, ← hF, hhq, hF]
    comp_unit := by rw [reassoc_of% hhi, hj₀, Category.comp_id]
    ι₀_unit := by rw [reassoc_of% hh₀, hj₀]
    ι₁_unit := by rw [reassoc_of% hh₁]
    triangle := R ◁ SSet.yonedaEquiv.symm d ≫ MapsExtending.family _ _ _ _
    triangle_comp := by
      rw [Category.assoc, MapsExtending.family_comp, whiskerLeft_fst_assoc]
    comp_triangle := by
      rw [← whisker_exchange_assoc, MapsExtending.family_base, whiskerLeft_fst_assoc]
    triangle_two := ?_
    triangle_one := ?_ }, σ, rfl, hσ₁, rfl, hσf⟩
  · rw [hd, hd₂, MapsExtending.δ_lift, MapsExtending.edge, Equiv.symm_apply_apply,
      MapsExtending.whiskerLeft_lift, ← Category.assoc, whiskerLeft_pathMap, a₁, a₀,
      pathMap_const_left, endIncl_zero_arrow, Category.assoc]
  · rw [hd, hd₁, ← MapsExtending.edge_eq_σ hF hB rfl (by rw [Category.assoc, hF])
      (by rw [whiskerRight_fst_assoc, hB]), MapsExtending.edge, Equiv.symm_apply_apply,
      MapsExtending.whiskerLeft_lift]

end FamilyAdjunction

end SatakeTheory

end
