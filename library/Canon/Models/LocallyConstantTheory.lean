import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Types.Basic


open CategoryTheory MonoidalCategory Opposite Topology

noncomputable section

namespace TopMfld.LocConstTheory

variable {n : ℕ} (A : Type) [TopologicalSpace A] [DiscreteTopology A]

@[instance_reducible]
def symmetricTypeOp : SymmetricCategory Typeᵒᵖ where
  toBraidedCategory := inferInstance
  symmetry _ _ := rfl

def sumEquiv (M N : Type) [TopologicalSpace M] [TopologicalSpace N] :
    C(M ⊕ N, A) ≃ C(M, A) × C(N, A) where
  toFun φ := (φ.comp ⟨Sum.inl, continuous_inl⟩, φ.comp ⟨Sum.inr, continuous_inr⟩)
  invFun p := ⟨Sum.elim p.1 p.2, p.1.continuous.sumElim p.2.continuous⟩
  left_inv φ := by ext x; cases x <;> rfl
  right_inv _ := rfl

def emptyEquiv : C(Empty, A) ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨Empty.elim, continuous_of_discreteTopology⟩
  left_inv φ := by ext x; exact x.elim
  right_inv _ := rfl

def functor : TopMfld n ⥤ Typeᵒᵖ where
  obj M := op C(M, A)
  map f := (TypeCat.ofHom fun φ : C(_, A) ↦ φ.comp f.1).op
  map_id _ := rfl
  map_comp _ _ := rfl

def coreMonoidal : (functor (n := n) A).CoreMonoidal where
  εIso := (Equiv.toIso (emptyEquiv A)).op
  μIso M N := (Equiv.toIso (sumEquiv A M N)).op
  μIso_hom_natural_left _ _ := rfl
  μIso_hom_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl

@[instance_reducible]
def monoidal : (functor (n := n) A).Monoidal := (coreMonoidal A).toMonoidal

@[instance_reducible]
def braided : (functor (n := n) A).Braided :=
  { monoidal A with braided _ _ := rfl }

theorem apply_eq_of_joined {M N : TopMfld n} {f g : M ⟶ N} (h : Joined f g) (φ : C(N, A))
    (x : M) : φ (f x) = φ (g x) := by
  obtain ⟨γ⟩ := h
  have hc : Continuous fun t ↦ φ (((γ t).1 : C(M, N)) x) :=
    φ.continuous.comp ((continuous_eval_const x).comp (continuous_subtype_val.comp γ.continuous))
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simp only [Path.source, Path.target] at this
  exact this

theorem isotopy {M N : TopMfld n} {f g : M ⟶ N} :
    Joined f g → (functor A).map f = (functor A).map g := fun h ↦
  congrArg (fun k : C(N, A) → C(M, A) ↦ (TypeCat.ofHom k).op)
    (funext fun φ ↦ ContinuousMap.ext (apply_eq_of_joined A h φ))

section Excision

variable {M : TopMfld n} (collar : C(M, Set.Icc (-1 : ℝ) 1)) {fiber : Type}
  [TopologicalSpace fiber]
  (triv : {x : M // (collar x : ℝ) ∈ Set.Ioo (-1) 1} ≃ₜ fiber × Set.Ioo (-1 : ℝ) 1)

include triv in
theorem apply_eq_of_fst_eq (U : Set M)
    (hU : ∀ x : M, (collar x : ℝ) ∈ Set.Ioo (-1) 1 → x ∈ U) (ρ : C(U, A))
    (p q : {x : M // (collar x : ℝ) ∈ Set.Ioo (-1) 1}) (hpq : (triv p).1 = (triv q).1) :
    ρ ⟨p.1, hU _ p.2⟩ = ρ ⟨q.1, hU _ q.2⟩ := by
  let r : {x : M // (collar x : ℝ) ∈ Set.Ioo (-1) 1} → A := fun y ↦ ρ ⟨y.1, hU _ y.2⟩
  have hr : Continuous r :=
    ρ.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hγ : Continuous fun s : Set.Ioo (-1 : ℝ) 1 ↦ r (triv.symm ((triv p).1, s)) :=
    hr.comp (triv.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have : PreconnectedSpace (Set.Ioo (-1 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have hc := PreconnectedSpace.constant inferInstance hγ (x := (triv p).2) (y := (triv q).2)
  change r p = r q
  have hp : triv.symm ((triv p).1, (triv p).2) = p := triv.symm_apply_apply p
  have hq : triv.symm ((triv p).1, (triv q).2) = q := by rw [hpq]; exact triv.symm_apply_apply q
  simp only [hp, hq] at hc
  exact hc

variable {minus plus cyl : TopMfld n} (ιMinus : minus ⟶ M) (ιPlus : plus ⟶ M)
  (ιCyl : cyl ⟶ M)
  (range_ιMinus : Set.range ιMinus = {x | (collar x : ℝ) < 1})
  (range_ιPlus : Set.range ιPlus = {x | -1 < (collar x : ℝ)})
  (range_ιCyl : Set.range ιCyl = {x | (collar x : ℝ) ∈ Set.Ioo (-1) 1})
  (actR : minus ⊗ cyl ⟶ minus) (actL : cyl ⊗ plus ⟶ plus) (glue : minus ⊗ plus ⟶ M)
  (fiberwise_actR_right : ∃ u : Set.Ioo (-1 : ℝ) 1 → Set.Ioo (-1 : ℝ) 1, StrictMono u ∧
    ∀ (y : cyl) (hy : (collar (ιCyl y) : ℝ) ∈ Set.Ioo (-1) 1),
      ∃ h : (collar (ιMinus (actR (Sum.inr y))) : ℝ) ∈ Set.Ioo (-1) 1,
        triv ⟨_, h⟩ = ((triv ⟨_, hy⟩).1, u (triv ⟨_, hy⟩).2))
  (fiberwise_actL_left : ∃ u : Set.Ioo (-1 : ℝ) 1 → Set.Ioo (-1 : ℝ) 1, StrictMono u ∧
    ∀ (y : cyl) (hy : (collar (ιCyl y) : ℝ) ∈ Set.Ioo (-1) 1),
      ∃ h : (collar (ιPlus (actL (Sum.inl y))) : ℝ) ∈ Set.Ioo (-1) 1,
        triv ⟨_, h⟩ = ((triv ⟨_, hy⟩).1, u (triv ⟨_, hy⟩).2))
  (exists_joined_glue_left : ∃ e : minus ⟶ minus, Joined e (𝟙 minus) ∧
    homMk (N := minus ⊗ plus) Sum.inl IsOpenEmbedding.inl ≫ glue = e ≫ ιMinus)
  (exists_joined_glue_right : ∃ e : plus ⟶ plus, Joined e (𝟙 plus) ∧
    homMk (N := minus ⊗ plus) Sum.inr IsOpenEmbedding.inr ≫ glue = e ≫ ιPlus)

include range_ιMinus range_ιPlus exists_joined_glue_left exists_joined_glue_right in
theorem ext_of_glue (Φ Φ' : C(M, A)) (h : ∀ z, Φ (glue z) = Φ' (glue z)) : Φ = Φ' := by
  ext x
  obtain ⟨e₁, he₁, hg₁⟩ := exists_joined_glue_left
  obtain ⟨e₂, he₂, hg₂⟩ := exists_joined_glue_right
  by_cases hx : (collar x : ℝ) < 1
  · obtain ⟨m, rfl⟩ : x ∈ Set.range ιMinus := range_ιMinus ▸ hx
    have hm : glue (Sum.inl m) = ιMinus (e₁ m) := congrArg (fun k ↦ k m) hg₁
    have k₁ := apply_eq_of_joined A he₁ (Φ.comp ιMinus.1) m
    have k₂ := apply_eq_of_joined A he₁ (Φ'.comp ιMinus.1) m
    change Φ (ιMinus (e₁ m)) = Φ (ιMinus m) at k₁
    change Φ' (ιMinus (e₁ m)) = Φ' (ιMinus m) at k₂
    rw [← k₁, ← k₂, ← hm]; exact h (Sum.inl m)
  · obtain ⟨m, rfl⟩ : x ∈ Set.range ιPlus := range_ιPlus ▸
      (show -1 < (collar x : ℝ) by linarith [(collar x).2.1, not_lt.1 hx])
    have hm : glue (Sum.inr m) = ιPlus (e₂ m) := congrArg (fun k ↦ k m) hg₂
    have k₁ := apply_eq_of_joined A he₂ (Φ.comp ιPlus.1) m
    have k₂ := apply_eq_of_joined A he₂ (Φ'.comp ιPlus.1) m
    change Φ (ιPlus (e₂ m)) = Φ (ιPlus m) at k₁
    change Φ' (ιPlus (e₂ m)) = Φ' (ιPlus m) at k₂
    rw [← k₁, ← k₂, ← hm]; exact h (Sum.inr m)

include range_ιMinus range_ιPlus range_ιCyl fiberwise_actR_right fiberwise_actL_left
  exists_joined_glue_left exists_joined_glue_right in
theorem exists_extend (ψ : C((minus ⊗ plus : TopMfld n), A))
    (hψ : ∀ y : cyl, ψ (Sum.inl (actR (Sum.inr y))) = ψ (Sum.inr (actL (Sum.inl y)))) :
    ∃ Φ : C(M, A), ∀ z, Φ (glue z) = ψ z := by
  let eM := ιMinus.2.isEmbedding.toHomeomorph
  let eP := ιPlus.2.isEmbedding.toHomeomorph
  let ψM : C(minus, A) := ψ.comp ⟨Sum.inl, continuous_inl⟩
  let ψP : C(plus, A) := ψ.comp ⟨Sum.inr, continuous_inr⟩
  let ρM : C(Set.range ιMinus, A) := ψM.comp eM.symm
  let ρP : C(Set.range ιPlus, A) := ψP.comp eP.symm
  have hM (m : minus) (h : ιMinus m ∈ Set.range ιMinus) : ρM ⟨ιMinus m, h⟩ = ψM m :=
    congrArg ψM (eM.symm_apply_apply m)
  have hP (m : plus) (h : ιPlus m ∈ Set.range ιPlus) : ρP ⟨ιPlus m, h⟩ = ψP m :=
    congrArg ψP (eP.symm_apply_apply m)
  have cM (x : M) (hx : (collar x : ℝ) ∈ Set.Ioo (-1) 1) : x ∈ Set.range ιMinus :=
    range_ιMinus ▸ hx.2
  have cP (x : M) (hx : (collar x : ℝ) ∈ Set.Ioo (-1) 1) : x ∈ Set.range ιPlus :=
    range_ιPlus ▸ hx.1
  have overlap (x : M) (h₁ : x ∈ Set.range ιMinus) (h₂ : x ∈ Set.range ιPlus) :
      ρM ⟨x, h₁⟩ = ρP ⟨x, h₂⟩ := by
    have hx : (collar x : ℝ) ∈ Set.Ioo (-1) 1 :=
      ⟨(range_ιPlus ▸ h₂ : x ∈ {x | -1 < (collar x : ℝ)}),
        (range_ιMinus ▸ h₁ : x ∈ {x | (collar x : ℝ) < 1})⟩
    obtain ⟨y, rfl⟩ : x ∈ Set.range ιCyl := range_ιCyl ▸ hx
    obtain ⟨u, -, hu⟩ := fiberwise_actR_right
    obtain ⟨v, -, hv⟩ := fiberwise_actL_left
    obtain ⟨k, hk⟩ := hu y hx
    obtain ⟨l, hl⟩ := hv y hx
    have e₁ := apply_eq_of_fst_eq A collar triv _ cM ρM ⟨_, hx⟩ ⟨_, k⟩
      (by rw [hk])
    have e₂ := apply_eq_of_fst_eq A collar triv _ cP ρP ⟨_, hx⟩ ⟨_, l⟩
      (by rw [hl])
    rw [e₁, e₂, hM, hP]
    exact hψ y
  let S : Bool → Set M := fun b ↦ bif b then Set.range ιMinus else Set.range ιPlus
  let φ : ∀ b, C(S b, A) := fun b ↦ match b with
    | true => ρM
    | false => ρP
  have hφ : ∀ (i j) (x : M) (hxi : x ∈ S i) (hxj : x ∈ S j),
      φ i ⟨x, hxi⟩ = φ j ⟨x, hxj⟩ := by
    rintro (_ | _) (_ | _) x hxi hxj
    · rfl
    · exact (overlap x hxj hxi).symm
    · exact overlap x hxi hxj
    · rfl
  have hS : ∀ x, ∃ b, S b ∈ 𝓝 x := fun x ↦ by
    by_cases hx : (collar x : ℝ) < 1
    · exact ⟨true, ιMinus.2.isOpen_range.mem_nhds (range_ιMinus ▸ hx)⟩
    · exact ⟨false, ιPlus.2.isOpen_range.mem_nhds (range_ιPlus ▸
        (show -1 < (collar x : ℝ) by linarith [(collar x).2.1, not_lt.1 hx]))⟩
  refine ⟨ContinuousMap.liftCover S φ hφ hS, ?_⟩
  obtain ⟨e₁, he₁, hg₁⟩ := exists_joined_glue_left
  obtain ⟨e₂, he₂, hg₂⟩ := exists_joined_glue_right
  rintro (m | m)
  · have hm : glue (Sum.inl m) = ιMinus (e₁ m) := congrArg (fun k ↦ k m) hg₁
    rw [hm]
    refine (ContinuousMap.liftCover_coe (i := true) (⟨ιMinus (e₁ m), ⟨_, rfl⟩⟩ : S true)).trans ?_
    exact (hM _ _).trans (apply_eq_of_joined A he₁ ψM m)
  · have hm : glue (Sum.inr m) = ιPlus (e₂ m) := congrArg (fun k ↦ k m) hg₂
    rw [hm]
    refine (ContinuousMap.liftCover_coe (i := false) (⟨ιPlus (e₂ m), ⟨_, rfl⟩⟩ : S false)).trans ?_
    exact (hP _ _).trans (apply_eq_of_joined A he₂ ψP m)

include range_ιMinus range_ιPlus range_ιCyl fiberwise_actR_right fiberwise_actL_left
  exists_joined_glue_left exists_joined_glue_right in
theorem excision {W : Typeᵒᵖ} (g : (functor A).obj (minus ⊗ plus) ⟶ W) :
    (functor A).map (actR ▷ plus) ≫ g =
        (functor A).map ((α_ minus cyl plus).hom ≫ minus ◁ actL) ≫ g →
      ∃! h : (functor A).obj M ⟶ W, (functor A).map glue ≫ h = g := by
  intro hg
  let G : unop W → C((minus ⊗ plus : TopMfld n), A) := fun w ↦ g.unop w
  have hψ (w : unop W) (y : cyl) :
      G w (Sum.inl (actR (Sum.inr y))) = G w (Sum.inr (actL (Sum.inl y))) :=
    DFunLike.congr_fun (congrArg
      (fun k ↦ (k.unop w : C(((minus ⊗ cyl) ⊗ plus : TopMfld n), A))) hg) (Sum.inl (Sum.inr y))
  have ex (w : unop W) := exists_extend A collar triv ιMinus ιPlus ιCyl range_ιMinus range_ιPlus
    range_ιCyl actR actL glue fiberwise_actR_right fiberwise_actL_left exists_joined_glue_left
    exists_joined_glue_right (G w) (hψ w)
  refine ⟨(TypeCat.ofHom fun w ↦ (ex w).choose).op, ?_, fun h hh ↦ ?_⟩
  · refine Quiver.Hom.unop_inj ?_
    ext w
    exact ContinuousMap.ext fun z ↦ (ex w).choose_spec z
  · refine Quiver.Hom.unop_inj ?_
    ext w
    refine ext_of_glue A collar ιMinus ιPlus range_ιMinus range_ιPlus glue
      exists_joined_glue_left exists_joined_glue_right _ _ fun z ↦ ?_
    exact (DFunLike.congr_fun (congrArg
      (fun k ↦ (k.unop w : C((minus ⊗ plus : TopMfld n), A))) hh) z).trans
      ((ex w).choose_spec z).symm

end Excision

end TopMfld.LocConstTheory
