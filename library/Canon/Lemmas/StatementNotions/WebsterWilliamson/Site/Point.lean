import Canon.Lemmas.StatementNotions.WebsterWilliamson.RegularCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantPresheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Sheaves on a point

A quotient stack is a point if its group acts simply transitively. The spectrum of an algebraically
closed field is then a chart on which the sections of sheaves are exact, since its coverings split.
The hypercohomology of a sheaf is computed by these sections, for all levels.

## Main definitions

* `WebsterWilliamson.QuotientStack.IsPoint`: the quotient stacks that are points.
* `WebsterWilliamson.QuotientStack.IsPoint.chart`: the spectrum of the field.
* `WebsterWilliamson.QuotientStack.IsPoint.homSection`: the sections on it that belong to a global
  section.

## Main results

* `WebsterWilliamson.QuotientStack.IsPoint.surjective_app`: the sections are exact.
* `WebsterWilliamson.QuotientStack.IsPoint.exists_homSection_eq`: sequences of sections for all
  levels come from global sections.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

section

variable {k : Type} [CommRing k]

/-- A quotient stack is a point if its group acts simply transitively on its space. -/
def IsPoint (S : QuotientStack k) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A],
    Nonempty (S.Points A) ∧ ∀ x y : S.Points A, ∃! g : S.Group A, g • x = y

variable {S : QuotientStack k} (hS : S.IsPoint) {A : Type} [CommRing A] [Algebra k A]

include hS

theorem IsPoint.group_ext {x : S.Points A} {g h : S.Group A} (e : g • x = h • x) : g = h :=
  ((hS A).2 x _).unique e rfl

theorem IsPoint.isSmooth [Algebra.FormallySmooth k A] (x : S.Points A) : IsSmooth x := by
  intro B _ _ I hI y f g h
  obtain ⟨f', rfl⟩ := Algebra.FormallySmooth.comp_surjective k A I hI f
  obtain ⟨g', hg', -⟩ := (hS B).2 (mapPoint f' x) y
  refine ⟨f', g', rfl, hS.group_ext (x := mapPoint ((Ideal.Quotient.mkₐ k I).comp f') x) ?_, hg'⟩
  rw [h, mapPoint_comp, ← mapPoint_smul, hg']

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (hS : S.IsPoint) {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

namespace IsPoint

variable (F) in
/-- The spectrum of the field as a chart. -/
def chart (m : ℕ) : Chart S F :=
  have : Algebra.FormallyEtale k F := .of_isSeparable k F
  .mk F (hS F).1.some (hS.isSmooth _) m

/-- The morphism to the spectrum of the field with a given power of the Frobenius automorphism. -/
def toChart (p : Chart S F) (n : ℤ) {m : ℕ} (h : p.level ≤ m) : p ⟶ hS.chart F m :=
  .mk ((IsScalarTower.toAlgHom k F p.ring).comp (Chart.frobenius k F ^ n).symm.toAlgHom) n
    (fun c ↦ congrArg (algebraMap F p.ring) ((Chart.frobenius k F ^ n).symm_apply_apply c))
    ((hS p.ring).2 p.point _).choose ((hS p.ring).2 p.point _).choose_spec.1 h

theorem hom_ext {p : Chart S F} {m : ℕ} {f g : p ⟶ hS.chart F m} (h : f.power = g.power) :
    f = g := by
  have e : f.algHom = g.algHom := AlgHom.ext fun c ↦ by
    obtain ⟨c, rfl⟩ := (Chart.frobenius k F ^ f.power).surjective c
    exact (f.algHom_frobenius c).trans ((g.algHom_frobenius c).symm.trans (by rw [h]; rfl))
  exact Chart.Hom.ext e h (hS.group_ext (f.translation_smul.trans
    ((congrArg (mapPoint · _) e).trans g.translation_smul.symm)))

section

variable {R : Type} [CommRing R] (E : Sheaf (etaleTopology S F) (ModuleCat.{0} R))

/-- The sections on the spectrum of the field, for a level. -/
abbrev Sections (m : ℕ) : Type := E.obj.obj (.op (hS.chart F m))

/-- The transition maps of the sections. -/
def transition {m m' : ℕ} (h : m ≤ m') : hS.Sections E m' →ₗ[R] hS.Sections E m :=
  (E.obj.map (hS.toChart (hS.chart F m) 0 h).op).hom

variable {E} {E' : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}

theorem transition_app (f : E ⟶ E') {m m' : ℕ} (h : m ≤ m') (x : hS.Sections E m') :
    hS.transition E' h (f.hom.app _ x) = f.hom.app _ (hS.transition E h x) :=
  (NatTrans.naturality_apply f.hom _ x).symm

theorem transition_eq {e : ∀ m, hS.Sections E m}
    (he : ∀ m : ℕ, hS.transition E m.le_succ (e (m + 1)) = e m) {m m' : ℕ} (h : m ≤ m') :
    hS.transition E h (e m') = e m := by
  induction m', h using Nat.le_induction with
  | base =>
    have h : hS.toChart (hS.chart F m) 0 (le_refl m) = 𝟙 _ := hS.hom_ext rfl
    exact congr(E.obj.map ($h).op (e m)).trans (by simp)
  | succ m' h ih =>
    have h' : hS.toChart (hS.chart F m) 0 (h.trans m'.le_succ) =
      hS.toChart _ 0 h ≫ hS.toChart (hS.chart F m') 0 m'.le_succ := hS.hom_ext rfl
    refine congr(E.obj.map ($h').op (e (m' + 1))).trans ?_
    rw [op_comp, Functor.map_comp]
    exact (congrArg _ (he m')).trans ih

variable [IsAlgClosed F]

variable (F) in
/-- The varieties over an algebraically closed field have points. -/
theorem nonempty_algHom (A : Type) [CommRing A] [Nontrivial A] [Algebra F A]
    [Algebra.FiniteType F A] : Nonempty (A →ₐ[F] F) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite F (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing F (A ⧸ m)
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId F (A ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ F m)⟩

theorem exists_fromChart (q : Chart S F) [Nontrivial q.ring] {m : ℕ} (h : m ≤ q.level) :
    ∃ f : hS.chart F m ⟶ q, f.power = 0 := by
  obtain ⟨f⟩ := nonempty_algHom F q.ring
  obtain ⟨g, hg, -⟩ := (hS F).2 (hS.chart F m).point (mapPoint (f.restrictScalars k) q.point)
  exact ⟨.mk (f.restrictScalars k) 0 f.commutes g hg h, rfl⟩

/-- Coverings of the spectrum of an algebraically closed field split. -/
theorem id_mem_of_mem_etaleTopology {m : ℕ} {R : Sieve (hS.chart F m)}
    (hR : R ∈ etaleTopology S F (hS.chart F m)) : R (𝟙 _) := by
  obtain ⟨q, f, hf, hf', Q, -⟩ := hR (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum F)
  have := Q.nontrivial
  obtain ⟨s, hs⟩ := hS.exists_fromChart q (m := m) hf'.level_eq.ge
  rw [show 𝟙 _ = s ≫ f from hS.hom_ext (by simp [hs, hf'.power_eq])]
  exact R.downward_closed hf s

/-- The sections on the spectrum of an algebraically closed field are exact. -/
theorem surjective_app (g : E ⟶ E') [Epi g] (m : ℕ) :
    Function.Surjective (g.hom.app (.op (hS.chart F m))) := fun s ↦ by
  have : Sheaf.IsLocallySurjective g := (Sheaf.isLocallySurjective_iff_epi' _ g).2 inferInstance
  obtain ⟨t, ht⟩ := hS.id_mem_of_mem_etaleTopology
    (Presheaf.imageSieve_mem (etaleTopology S F) g.hom s)
  exact ⟨t, ht.trans (by simp)⟩

end

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem regularAut_zpow_single (j n : ℤ) (r : ℤ_[ℓ]) (m : ℕᵒᵖ) :
    (regularAut ℓ ^ j).hom.app m (Finsupp.single n r) = Finsupp.single (n + j) r := by
  have h (n : ℤ) : (regularAut ℓ).hom.app m (Finsupp.single n r) = Finsupp.single (n + 1) r :=
    Finsupp.domLCongr_single ..
  have h' (n : ℤ) : (regularAut ℓ).inv.app m (Finsupp.single n r) = Finsupp.single (n - 1) r :=
    Finsupp.domLCongr_single ..
  induction j generalizing n with
  | zero => exact congrArg (Finsupp.single · r) (add_zero n).symm
  | succ j hj =>
    rw [zpow_add_one]
    exact (congrArg _ (h n)).trans ((hj _).trans (by ring_nf))
  | pred j hj =>
    rw [zpow_sub_one]
    exact (congrArg _ (h' n)).trans ((hj _).trans (by ring_nf))

variable {E : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}

theorem constantPresheaf_app_single (f : constantPresheaf S F _ (regularAut ℓ) ⟶ E.obj)
    (p : Chart S F) (n : ℤ) (r : ℤ_[ℓ]) :
    f.app (.op p) (Finsupp.single n r) = E.obj.map (hS.toChart p n le_rfl).op
      (f.app (.op (hS.chart F p.level)) (Finsupp.single 0 r)) := by
  refine (congrArg (f.app (.op p)) ?_).trans
    (NatTrans.naturality_apply f (hS.toChart p n le_rfl).op (Finsupp.single 0 r))
  exact ((regularAut_zpow_single n 0 r _).trans (by rw [zero_add])).symm

/-- The sections on the spectrum of the field that belong to a global section. -/
def homSection (f : regularSheaf S F ℓ ⟶ E) (m : ℕ) : hS.Sections E m :=
  f.hom.app _ (LocallyConstant.const _ (Finsupp.single 0 1))

theorem transition_homSection (f : regularSheaf S F ℓ ⟶ E) (m : ℕ) :
    hS.transition E m.le_succ (hS.homSection f (m + 1)) = hS.homSection f m :=
  (NatTrans.naturality_apply (constantHom _ (regularAut ℓ) ≫ f.hom)
    (hS.toChart (hS.chart F m) 0 m.le_succ).op (Finsupp.single 0 1)).symm

theorem homSection_injective : Function.Injective (hS.homSection (E := E)) := fun f g h ↦ by
  have key (f : regularSheaf S F ℓ ⟶ E) := hS.constantPresheaf_app_single
    (constantHom _ (regularAut ℓ) ≫ f.hom)
  refine (bijective_constantHom _ _ E).1 (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
    (Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_)))
  exact (key f p.unop n 1).trans ((congrArg (E.obj.map _) (congrFun h _)).trans
    (key g p.unop n 1).symm)

/-- The sections on the spectrum of the field, for all levels, that are compatible with the
transition maps come from a global section. -/
theorem exists_homSection_eq {e : ∀ m, hS.Sections E m}
    (he : ∀ m : ℕ, hS.transition E m.le_succ (e (m + 1)) = e m) :
    ∃ f : regularSheaf S F ℓ ⟶ E, hS.homSection f = e := by
  let b (p : Chart S F) (n : ℤ) := E.obj.map (hS.toChart p n le_rfl).op (e p.level)
  have hb {p q : Chart S F} (f : p ⟶ q) (n : ℤ) : b p (n + f.power) = E.obj.map f.op (b q n) := by
    have h : f ≫ hS.toChart q n le_rfl = hS.toChart p (n + f.power) le_rfl ≫
        hS.toChart (hS.chart F p.level) 0 f.level_le :=
      hS.hom_ext ((add_comm f.power n).trans (add_zero _).symm)
    have h' := congr(E.obj.map ($h).op (e q.level))
    rw [op_comp, Functor.map_comp, op_comp, Functor.map_comp] at h'
    exact (congrArg _ (hS.transition_eq he f.level_le)).symm.trans h'.symm
  let a : constantPresheaf S F _ (regularAut ℓ) ⟶ E.obj :=
    { app p := ModuleCat.ofHom (Finsupp.linearCombination ℤ_[ℓ] (b p.unop))
      naturality p q f := ModuleCat.hom_ext (Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring <|
        (congrArg (Finsupp.linearCombination ℤ_[ℓ] (b q.unop))
          (regularAut_zpow_single f.unop.power n 1 _)).trans <| by
        rw [Finsupp.linearCombination_single, one_smul, hb]
        exact congrArg (E.obj.map f) ((Finsupp.linearCombination_single ..).trans
          (one_smul _ _)).symm) }
  obtain ⟨f, hf⟩ := (bijective_constantHom _ _ E).2 a
  refine ⟨f, funext fun m ↦
    congr(($hf).app (.op (hS.chart F m)) (Finsupp.single 0 1)).trans ?_⟩
  exact ((Finsupp.linearCombination_single ..).trans (one_smul _ _)).trans
    (hS.transition_eq he le_rfl)

end IsPoint

end WebsterWilliamson.QuotientStack
