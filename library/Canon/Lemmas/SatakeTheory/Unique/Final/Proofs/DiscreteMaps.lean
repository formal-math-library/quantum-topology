import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.MapValues
import Canon.Lemmas.SatakeTheory.Unique.Linear.FullRestriction

/-!
# Transformations of maps with discrete mapping spaces

Let `Q` be a class of objects of a family `A` over a category `N` such that the mapping spaces
between members of `Q` are discrete.  Transformations between maps `T ⟶ A` over `N` with values in
`Q` that are given on a part of `T` are natural families of classes of vertical edges, and squares
of transformations commute if they do so at all points.

## Main results

* `SatakeTheory.MapsExtending.isSquare_of_valueAt`: squares commute if they do at all points.
* `SatakeTheory.MapsExtending.exists_edge_of_natural`: natural families are transformations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  MorphismProperty InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- Homotopies with the same ends agree on the boundary. -/
theorem whiskerLeft_boundary_comp_eq_iff {K X : SSet.{u}} {f g : K ⊗ Δ[1] ⟶ X} :
    K ◁ ∂Δ[1].ι ≫ f = K ◁ ∂Δ[1].ι ≫ g ↔ ι₀ ≫ f = ι₀ ≫ g ∧ ι₁ ≫ f = ι₁ ≫ g := by
  have : Epi (fst K Δ[0]) := epi_of_epi_fac (h := 𝟙 K) (lift_fst (𝟙 K)
    (stdSimplex.isTerminalObj₀.from K))
  have key : ∀ i : Fin 2, K ◁ boundary.ι i ≫ K ◁ ∂Δ[1].ι = K ◁ stdSimplex.δ i := fun i => by
    rw [← MonoidalCategory.whiskerLeft_comp, boundary.ι_ι]
  have h₁ : (K ◁ stdSimplex.δ (1 : Fin 2) ≫ f = K ◁ stdSimplex.δ 1 ≫ g) ↔ ι₀ ≫ f = ι₀ ≫ g := by
    rw [whiskerLeft_δ_one_eq, Category.assoc, Category.assoc, cancel_epi]
  have h₀ : (K ◁ stdSimplex.δ (0 : Fin 2) ≫ f = K ◁ stdSimplex.δ 0 ≫ g) ↔ ι₁ ≫ f = ι₁ ≫ g := by
    rw [whiskerLeft_δ_zero_eq, Category.assoc, Category.assoc, cancel_epi]
  rw [← h₀, ← h₁]
  refine ⟨fun h => ?_, fun ⟨h₁, h₀⟩ => MonoidalClosed.curry_injective
    (boundary.hom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))⟩
  · rw [← key, ← key, Category.assoc, h, Category.assoc, Category.assoc, h, Category.assoc]
    exact ⟨rfl, rfl⟩
  all_goals
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      reassoc_of% key, reassoc_of% key]
  · rw [h₀]
  · rw [h₁]

namespace MapsExtending

variable {B T A N : SSet.{u}} {t : B ⟶ T} {p : T ⟶ N} {q : A ⟶ N} {j : B ⟶ A}

variable {Q : Set (A _⦋0⦌)} {j' : B ⟶ (InfinityCat.fullSubcomplex A Q : SSet.{u})}

/-- Families of maps with values in a class are families of maps to the full subcategory. -/
theorem exists_comp_postcomp_eq {L : SSet.{u}}
    (g : L ⟶ MapsExtending t p q (j' ≫ (InfinityCat.fullSubcomplex A Q).ι))
    (hg : ∀ l v, (valueAt t p q _ v).app _ (g.app _ l) ∈ Q) :
    ∃ g' : L ⟶ MapsExtending t p ((InfinityCat.fullSubcomplex A Q).ι ≫ q) j',
      g' ≫ postcomp t p j' _ rfl = g := by
  let f : T ⊗ L ⟶ A := T ◁ g ≫ family t p q _
  have hf : Subcomplex.range f ≤ InfinityCat.fullSubcomplex A Q :=
    range_le_fullSubcomplex f fun ⟨v, l⟩ => by
      refine Set.mem_of_eq_of_mem ?_ (hg l v)
      exact congrArg (fun x => (family t p q _).app _ (x, g.app _ l))
        (SSet.const_app_vertex v (g.app _ l)).symm
  have hι : Subcomplex.lift f hf ≫ (InfinityCat.fullSubcomplex A Q).ι = f := Subcomplex.lift_ι _ _
  refine ⟨lift (Subcomplex.lift f hf) ?_ ?_, hom_ext ?_⟩
  · rw [reassoc_of% hι, Category.assoc, family_comp, whiskerLeft_fst_assoc]
  · rw [← cancel_mono (InfinityCat.fullSubcomplex A Q).ι, Category.assoc, hι,
      ← whisker_exchange_assoc, family_base, whiskerLeft_fst_assoc, Category.assoc]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_postcomp, ← Category.assoc,
      whiskerLeft_lift, hι]

/-- A full subcategory with discrete mapping spaces is a category over the base. -/
theorem exists_isStrictSegal [N.IsStrictSegal] [Quasicategory A] [InnerFibration q]
    (hfill : ∀ x ∈ Q, ∀ y ∈ Q, ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ A.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ A.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β) :
    ∃ (E : SSet.{u}) (_ : E.IsStrictSegal) (η : (InfinityCat.fullSubcomplex A Q : SSet.{u}) ⟶ E)
      (r : E ⟶ N), η ≫ r = (InfinityCat.fullSubcomplex A Q).ι ≫ q ∧ InnerFibration r ∧
        (monomorphisms SSet.{u}).rlp η ∧
          ∀ {x y : (InfinityCat.fullSubcomplex A Q : SSet.{u}) _⦋0⦌} (e e' : Edge x y),
            η.app _ e.edge = η.app _ e'.edge ↔
              HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  let P : SSet.{u} := (InfinityCat.fullSubcomplex A Q : SSet.{u})
  let f : P ⟶ N := (InfinityCat.fullSubcomplex A Q).ι ≫ q
  obtain ⟨η, hη, hη'⟩ := LanglandsTheory.exists_trivialFibration_toNerve (P := P)
    (LanglandsTheory.exists_filler_mapSpace_fullSubcomplex Q hfill)
  have hobj : ∀ x : P _⦋0⦌, nerveEquiv (η.app _ x) = HomotopyCategory.mk x :=
    fun x => congrArg Arrow.leftFunc.obj (hη (Edge.id x))
  have hinj : Function.Injective (η.app (op ⦋0⦌)) := fun x y h => congrArg (fun z => z.as.as)
    ((hobj x).symm.trans ((congrArg nerveEquiv h).trans (hobj y)))
  have hhom : ∀ {x y : P _⦋0⦌} (e e' : Edge x y), η.app _ e.edge = η.app _ e'.edge ↔
      HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := fun e e' => by
    refine ⟨fun h => Arrow.mk_injective _ _ ((hη e).symm.trans ((congrArg (fun t => Arrow.mk
      (nerve.homEquiv t)) (Edge.ext h : e.map η = e'.map η)).trans (hη e'))), fun h => ?_⟩
    exact congrArg Edge.edge (nerve.homEquiv.injective (Arrow.mk_injective _ _
      ((hη e).trans ((congrArg Arrow.mk h).trans (hη e').symm))) : e.map η = e'.map η)
  have := hη' (Subcomplex.ι (⊥ : (nerve ((truncation 2).obj P).HomotopyCategory).Subcomplex))
    (monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to P) (Subcomplex.ι ⊥) η (𝟙 _) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hs : sq.lift ≫ η = 𝟙 _ := sq.fac_right
  suffices h : η ≫ sq.lift ≫ f = f from ⟨_, inferInstance, η, sq.lift ≫ f, h,
    ⟨innerFibrations.of_retract (g := f)
      { i := Arrow.homMk sq.lift (𝟙 N) (by simp)
        r := Arrow.homMk η (𝟙 N) (by simp [h])
        retract := by ext1 <;> simp [hs] }
      (innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι Q).mem InnerFibration.mem)⟩,
    hη', hhom⟩
  refine hom_ext_of_app_one fun e => ?_
  have he : η.app _ (sq.lift.app _ (η.app _ e)) = η.app _ e :=
    congrArg (fun g : nerve _ ⟶ nerve _ => g.app _ (η.app _ e)) hs
  have hδ : ∀ i, P.δ i (sq.lift.app _ (η.app _ e)) = P.δ i e := fun i => hinj (by
    rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, he])
  let a : Edge (P.δ 1 e) (P.δ 0 e) := Edge.mk' e
  let b : Edge (P.δ 1 e) (P.δ 0 e) := Edge.mk _ (hδ 1) (hδ 0)
  obtain ⟨S⟩ := (TwoCells.nonempty_compStruct_iff b (Edge.id _) a).2 (by
    refine (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans ?_
    exact (Category.comp_id _).trans ((hhom b a).1 he))
  have hS : f.app _ S.simplex = N.σ 1 (f.app _ b.edge) := by
    refine eq_of_δ_two_of_δ_zero ?_ ?_
    · rw [← SSet.δ_naturality_apply, S.d₂]
      exact (SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) _).symm
    · rw [← SSet.δ_naturality_apply, S.d₀]
      refine Eq.trans ?_ (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl
        (f.app _ b.edge)).symm
      rw [← SSet.δ_naturality_apply, ← SSet.σ_naturality_apply]
      exact congrArg (fun x => f.app _ (P.σ 0 x)) b.tgt_eq.symm
  have h := congrArg (N.δ 1) hS
  rw [← SSet.δ_naturality_apply, S.d₁] at h
  exact (h.trans (SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) _)).symm

/-- Squares in a full subcategory are those in the whole. -/
theorem isSquare_fullSubcomplex {a b c d : (InfinityCat.fullSubcomplex A Q : SSet.{u}) _⦋1⦌}
    (h : IsSquare a.1 b.1 c.1 d.1) : IsSquare a b c d := by
  obtain ⟨σ, τ, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨⟨σ, CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero Q σ (h₁.symm ▸ a.2)
    (h₂.symm ▸ b.2)⟩, ⟨τ, CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero Q τ (h₃.symm ▸ c.2)
      (h₄.symm ▸ d.2)⟩, Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄,
        Subtype.ext h₅⟩

/-- Transformations between maps with values in a class are ones of maps to the full subcategory. -/
theorem exists_postcomp_edge_eq
    {x y : MapsExtending t p q (j' ≫ (InfinityCat.fullSubcomplex A Q).ι) _⦋0⦌}
    (hx : ∀ v, (valueAt t p q _ v).app _ x ∈ Q) (hy : ∀ v, (valueAt t p q _ v).app _ y ∈ Q)
    (e : Edge x y) : ∃ e' : MapsExtending t p ((InfinityCat.fullSubcomplex A Q).ι ≫ q) j' _⦋1⦌,
      (postcomp t p j' _ rfl).app _ e' = e.edge := by
  obtain ⟨g, hg⟩ := exists_comp_postcomp_eq (SSet.yonedaEquiv.symm e.edge) fun l v => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective l
    fin_cases i
    · exact Set.mem_of_eq_of_mem (congrArg _ ((yonedaEquiv_symm_app_zero e.edge).trans e.src_eq))
        (hx v)
    · exact Set.mem_of_eq_of_mem (congrArg _ ((yonedaEquiv_symm_app_one e.edge).trans e.tgt_eq))
        (hy v)
  exact ⟨SSet.yonedaEquiv g, by rw [← SSet.yonedaEquiv_comp, hg, Equiv.apply_symm_apply]⟩

variable [N.IsStrictSegal] [Quasicategory A] [InnerFibration q] [Mono t]
  (hfill : ∀ x ∈ Q, ∀ y ∈ Q, ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ A.mapSpace x y),
    ∃ σ : Δ[n + 2] ⟶ A.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)

include hfill

/-- **Squares of transformations commute if they do at all points**, between maps whose values have
discrete mapping spaces. -/
theorem isSquare_of_valueAt {x y z w : MapsExtending t p q j _⦋0⦌}
    (hx : ∀ v, (valueAt t p q j v).app _ x ∈ Q) (hy : ∀ v, (valueAt t p q j v).app _ y ∈ Q)
    (hz : ∀ v, (valueAt t p q j v).app _ z ∈ Q) (hw : ∀ v, (valueAt t p q j v).app _ w ∈ Q)
    (a : Edge x y) (b : Edge y w) (c : Edge x z) (d : Edge z w)
    (h : ∀ v, IsSquare ((valueAt t p q j v).app _ a.edge) ((valueAt t p q j v).app _ b.edge)
      ((valueAt t p q j v).app _ c.edge) ((valueAt t p q j v).app _ d.edge)) :
    IsSquare a.edge b.edge c.edge d.edge := by
  obtain ⟨Φ, hΦ, hΦj, rfl⟩ := exists_eq_vertex x
  obtain ⟨j', rfl⟩ : ∃ j' : B ⟶ (InfinityCat.fullSubcomplex A Q : SSet.{u}),
      j' ≫ (InfinityCat.fullSubcomplex A Q).ι = j := ⟨Subcomplex.lift j
    (range_le_fullSubcomplex j fun b => by
      have h := hx (t.app _ b)
      rw [valueAt_vertex] at h
      exact Set.mem_of_eq_of_mem (congrArg (fun f : B ⟶ A => f.app _ b) hΦj.symm) h),
    Subcomplex.lift_ι _ _⟩
  obtain ⟨E, _, η, r, hr, _, hη, -⟩ := exists_isStrictSegal (q := q) hfill
  let π := postcomp t p (q' := q) j' (InfinityCat.fullSubcomplex A Q).ι rfl
  have hπ : Mono π := ⟨fun g g' h => hom_ext (by
    have h := congrArg (T ◁ · ≫ family t p q _) h
    rwa [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      whiskerLeft_postcomp, ← Category.assoc, ← Category.assoc, cancel_mono] at h)⟩
  obtain ⟨a', ha⟩ := exists_postcomp_edge_eq hx hy a
  obtain ⟨b', hb⟩ := exists_postcomp_edge_eq hy hw b
  obtain ⟨c', hc⟩ := exists_postcomp_edge_eq hx hz c
  obtain ⟨d', hd⟩ := exists_postcomp_edge_eq hz hw d
  suffices h : IsSquare a' b' c' d' by
    rw [← ha, ← hb, ← hc, ← hd]
    exact h.map π
  have : InnerFibration ((InfinityCat.fullSubcomplex A Q).ι ≫ q) :=
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι Q).mem InnerFibration.mem⟩
  let M := MapsExtending t p ((InfinityCat.fullSubcomplex A Q).ι ≫ q) j'
  have hinj : Function.Injective (π.app (op ⦋0⦌)) :=
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  have hδ : ∀ {i k : Fin 2} {e e' : M _⦋1⦌}, (MapsExtending t p q _).δ i (π.app _ e) =
      (MapsExtending t p q _).δ k (π.app _ e') → M.δ i e = M.δ k e' := fun h => hinj (by
    rwa [SSet.δ_naturality_apply, SSet.δ_naturality_apply])
  let ρ := postcomp t p j' η hr
  let a₁ : Edge (X := M) _ _ := Edge.mk' a'
  let b₁ : Edge (X := M) (M.δ 0 a') _ := Edge.mk b'
    (hδ ((congrArg _ hb).trans (b.src_eq.trans (a.tgt_eq.symm.trans (congrArg _ ha).symm)))) rfl
  let c₁ : Edge (X := M) (M.δ 1 a') _ := Edge.mk c'
    (hδ ((congrArg _ hc).trans (c.src_eq.trans (a.src_eq.symm.trans (congrArg _ ha).symm)))) rfl
  let d₁ : Edge (X := M) (M.δ 0 c') (M.δ 0 b') := Edge.mk d'
    (hδ ((congrArg _ hd).trans (d.src_eq.trans (c.tgt_eq.symm.trans (congrArg _ hc).symm))))
    (hδ ((congrArg _ hd).trans (d.tgt_eq.trans (b.tgt_eq.symm.trans (congrArg _ hb).symm))))
  refine isSquare_of_isEquivalence (isEquivalence_of_trivialFibration ρ
    fun n => rlp_postcomp hr hη _ (.infer_property _)) a₁ b₁ c₁ d₁
      (isSquare_of_valueAt_of_isStrictSegal (a₁.map ρ) (b₁.map ρ) (c₁.map ρ) (d₁.map ρ) fun v => ?_)
  have hv : ∀ e : M _⦋1⦌, (valueAt t p r _ v).app _ (ρ.app _ e) =
      η.app _ ((valueAt t p _ j' v).app _ e) := fun e =>
    congrArg (fun f : M ⟶ E => f.app _ e) (postcomp_comp_valueAt η hr v)
  have hv' : ∀ e : M _⦋1⦌,
      ((valueAt t p _ j' v).app _ e).1 = (valueAt t p q _ v).app _ (π.app _ e) := fun e =>
    congrArg (fun f : M ⟶ A => f.app _ e) (postcomp_comp_valueAt _ rfl v).symm
  have key : IsSquare ((valueAt t p _ j' v).app _ a') ((valueAt t p _ j' v).app _ b')
      ((valueAt t p _ j' v).app _ c') ((valueAt t p _ j' v).app _ d') := isSquare_fullSubcomplex (by
    rw [hv', hv', hv', hv', ha, hb, hc, hd]
    exact h v)
  have k := key.map η
  rwa [← hv, ← hv, ← hv, ← hv] at k

/-- **Natural families of classes of vertical edges are transformations**, between maps whose values
have discrete mapping spaces. -/
theorem exists_edge_of_natural {Φ Ψ : T ⟶ A} {hΦ : Φ ≫ q = p} {hΦj : t ≫ Φ = j} {hΨ : Ψ ≫ q = p}
    {hΨj : t ≫ Ψ = j} (hΦQ : ∀ x, Φ.app _ x ∈ Q) (hΨQ : ∀ x, Ψ.app _ x ∈ Q)
    (e : ∀ x : T _⦋0⦌, Edge (Φ.app _ x) (Ψ.app _ x))
    (hvert : ∀ x, q.app _ (e x).edge = N.σ 0 (p.app _ x))
    (hbase : ∀ b, (e (t.app _ b)).edge = A.σ 0 (j.app _ b))
    (hnat : ∀ {x y : T _⦋0⦌} (a : Edge x y),
      HomotopyCategory.homMk (e x).toTruncated ≫ HomotopyCategory.homMk (a.map Ψ).toTruncated =
        HomotopyCategory.homMk (a.map Φ).toTruncated ≫ HomotopyCategory.homMk (e y).toTruncated) :
    ∃ e' : Edge (vertex Φ hΦ hΦj) (vertex Ψ hΨ hΨj), ∀ x, HomotopyCategory.homMk (((e'.map
      (valueAt t p q j x)).ofEq (valueAt_vertex hΦ hΦj x) (valueAt_vertex hΨ hΨj x)).toTruncated) =
        HomotopyCategory.homMk (e x).toTruncated := by
  obtain ⟨E, _, η, r, hr, _, hη, hηe⟩ := exists_isStrictSegal (q := q) hfill
  let ι := (InfinityCat.fullSubcomplex A Q).ι
  let Φ₁ := Subcomplex.lift Φ (range_le_fullSubcomplex Φ hΦQ)
  let Ψ₁ := Subcomplex.lift Ψ (range_le_fullSubcomplex Ψ hΨQ)
  let e₁ (x : T _⦋0⦌) : Edge (Φ₁.app _ x) (Ψ₁.app _ x) := Edge.mk
    ⟨(e x).edge, mem_fullSubcomplex_of_edge (e x) (hΦQ x) (hΨQ x)⟩ (Subtype.ext (e x).src_eq)
      (Subtype.ext (e x).tgt_eq)
  obtain ⟨h, h₀, h₁, hh⟩ := LanglandsTheory.exists_transformation_of_natural
    (LanglandsTheory.exists_filler_mapSpace_fullSubcomplex Q hfill) Φ₁ Ψ₁ e₁ fun {x y} a =>
      (isSquare_iff (e₁ x) (a.map Ψ₁) (a.map Φ₁) (e₁ y)).1 (isSquare_fullSubcomplex
        ((isSquare_iff (e x) (a.map Ψ) (a.map Φ) (e y)).2 (hnat a)))
  have hcomp : ∀ x, η.app _ (h.app _ (T.σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) =
      η.app _ (e₁ x).edge := fun x => by
    rw [← component_eq_app_σ]
    exact (hηe _ _).2 (hh x)
  have hj : t ≫ Ψ₁ = t ≫ Φ₁ := (cancel_mono ι).1 (hΨj.trans hΦj.symm)
  have hB : t ▷ Δ[1] ≫ h ≫ η = fst B Δ[1] ≫ (t ≫ Φ₁) ≫ η := by
    refine cylinder_hom_ext ?_ ?_ fun b => ?_
    · rw [ι₀_comp_assoc, reassoc_of% h₀, ι₀_fst_assoc, Category.assoc]
    · rw [ι₁_comp_assoc, reassoc_of% h₁, ι₁_fst_assoc, ← hj, Category.assoc]
    · have hb := hcomp (t.app _ b)
      rw [← SSet.σ_naturality_apply] at hb
      exact hb.trans (congrArg (η.app _) (Subtype.ext ((hbase b).trans
        ((SSet.σ_naturality_apply j 0 b).symm.trans
          (congrArg (fun f : B ⟶ A => f.app _ (B.σ 0 b)) hΦj.symm)))))
  have hN : h ≫ ι ≫ q = fst T Δ[1] ≫ p := by
    refine cylinder_hom_ext ?_ ?_ fun x => ?_
    · rw [reassoc_of% h₀, ι₀_fst_assoc]
      exact hΦ
    · rw [reassoc_of% h₁, ι₁_fst_assoc]
      exact hΨ
    · have hr' : ∀ y, r.app (op ⦋1⦌) (η.app _ y) = q.app _ y.1 := fun y =>
        congrArg (fun f : (InfinityCat.fullSubcomplex A Q : SSet.{u}) ⟶ N => f.app _ y) hr
      exact ((hr' _).symm.trans ((congrArg (r.app _) (hcomp x)).trans ((hr' _).trans
        (hvert x)))).trans (SSet.σ_naturality_apply p 0 x).symm
  obtain ⟨l, hl, hlB, hlT⟩ := exists_lift_pushoutProduct_of_rlp hη t ∂Δ[1].ι (h ≫ η)
    (fst _ _ ≫ t ≫ Φ₁) (T ◁ ∂Δ[1].ι ≫ h) (by rw [hB, Category.assoc]) (Category.assoc _ _ _) (by
      rw [← whisker_exchange_assoc, whiskerLeft_boundary_comp_eq_iff, ι₀_comp_assoc,
        ι₁_comp_assoc, h₀, h₁, ι₀_fst_assoc, ι₁_fst_assoc]
      exact ⟨rfl, hj⟩)
  obtain ⟨l₀, l₁⟩ := whiskerLeft_boundary_comp_eq_iff.1 hlT
  rw [h₀] at l₀
  rw [h₁] at l₁
  have hlq : (l ≫ ι) ≫ q = fst _ _ ≫ p := by
    rw [Category.assoc, ← hN]
    exact (congrArg (l ≫ ·) hr.symm).trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ r) hl)).trans ((Category.assoc _ _ _).trans (congrArg (h ≫ ·) hr)))
  have hlj : t ▷ _ ≫ l ≫ ι = fst _ _ ≫ j := by
    rw [reassoc_of% hlB, ← hΦj]
    rfl
  refine ⟨Edge.mk (edge (l ≫ ι) hlq hlj) (edge_src ?_) (edge_tgt ?_), fun x => ?_⟩
  · rw [reassoc_of% l₀]
    rfl
  · rw [reassoc_of% l₁]
    rfl
  · have hx : η.app _ (MapEdge.component l l₀ l₁ x).edge = η.app _ (e₁ x).edge := by
      refine Eq.trans ?_ (hcomp x)
      rw [← component_eq_app_σ]
      exact congrArg (fun f => SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ f)) hl
    refine Eq.trans (congrArg HomotopyCategory.homMk (congrArg Edge.toTruncated (Edge.ext ?_)))
      (congrArg (mapHomotopyCategory ((truncation 2).map ι)).map ((hηe _ _).1 hx))
    exact valueAt_edge x

end MapsExtending

end SatakeTheory

end
