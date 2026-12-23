import Canon.Other.Proofs.HigherCategory.SegalSpace.Truncated
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Diagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Multi
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.ThinIndex
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Homotopy discrete spaces

A homotopy discrete space is weakly equivalent to its set of components. A homotopy pullback of
two of them over a contractible space is one, with the pairs of components as components. Over a
contractible base the fibre of a fibration is weakly equivalent to the total space.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Canon

/-- A space which receives a weak equivalence from a homotopy discrete one is homotopy discrete. -/
theorem isHomotopyDiscrete_of_source {S S' : SSet.{0}} {h : S ⟶ S'} (hh : IsWeakEquivalence h)
    (hS : IsHomotopyDiscrete S) : IsHomotopyDiscrete S' := by
  obtain ⟨T, f, hf⟩ := hS
  let e := Equiv.ofBijective _ hh.bijective_mapπ₀
  let φ : SSet.π₀ S → T := SSet.π₀.lift (fun x ↦ f.app _ x) fun x y g ↦
    eq_of_π₀_mk_eq ((SSet.mapπ₀_mk f x).symm.trans
      ((congrArg _ (SSet.π₀.sound g)).trans (SSet.mapπ₀_mk f y)))
  have e' : h ≫ toDiscrete (φ ∘ e.symm) = f := discreteSSet_hom_ext fun x ↦ by
    refine (toDiscrete_app_zero (φ ∘ e.symm) (h.app _ x)).trans ?_
    refine (congrArg φ (e.symm_apply_eq.2 ?_)).trans (SSet.π₀.lift_mk _ _ _)
    exact (SSet.mapπ₀_mk h x).symm
  exact ⟨T, _, (IsWeakEquivalence.comp_iff_right hh).1 (e' ▸ hf)⟩

/-- A map to a set given on components is a weak equivalence only if it is a bijection of
components with the set. -/
theorem bijective_of_isWeakEquivalence_toDiscrete {S : SSet.{0}} {T : Type} (φ : SSet.π₀ S → T)
    (h : IsWeakEquivalence (toDiscrete φ)) : Function.Bijective φ := by
  let τ : SSet.π₀ (discreteSSet T) → T :=
    SSet.π₀.lift (X := discreteSSet T) (fun t ↦ t) fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq
  have hτ : Function.Bijective τ := by
    refine ⟨fun a b ↦ ?_, fun t ↦ ⟨SSet.π₀.mk t, SSet.π₀.lift_mk _ _ _⟩⟩
    obtain ⟨x, rfl⟩ := a.mk_surjective
    obtain ⟨y, rfl⟩ := b.mk_surjective
    simp only [τ, SSet.π₀.lift_mk]
    exact congrArg SSet.π₀.mk
  have e : φ = τ ∘ SSet.mapπ₀ (toDiscrete φ) := funext fun c ↦ by
    obtain ⟨x, rfl⟩ := c.mk_surjective
    rw [Function.comp_apply, SSet.mapπ₀_mk]
    refine ((SSet.π₀.lift_mk (X := discreteSSet T) (fun t ↦ t) _ _).trans ?_).symm
    exact toDiscrete_app_zero φ x
  rw [e]
  exact hτ.comp h.bijective_mapπ₀

/-- A homotopy discrete space is weakly equivalent to its set of components. -/
theorem IsHomotopyDiscrete.toDiscrete_id {S : SSet.{0}} (hS : IsHomotopyDiscrete S) :
    IsWeakEquivalence (toDiscrete (X := S) id) := by
  obtain ⟨T, f, hf⟩ := hS
  let φ : SSet.π₀ S → T := SSet.π₀.lift (fun x ↦ f.app _ x) fun x y g ↦
    eq_of_π₀_mk_eq ((SSet.mapπ₀_mk f x).symm.trans
      ((congrArg _ (SSet.π₀.sound g)).trans (SSet.mapπ₀_mk f y)))
  have e : toDiscrete φ = f := discreteSSet_hom_ext fun x ↦
    (toDiscrete_app_zero φ x).trans (SSet.π₀.lift_mk _ _ _)
  have hφ := bijective_of_isWeakEquivalence_toDiscrete φ (e.symm ▸ hf)
  have e' : toDiscrete (X := S) id ≫ discreteMap φ = f := by
    rw [← e]
    exact discreteSSet_hom_ext fun x ↦ rfl
  exact (IsWeakEquivalence.comp_iff_left (isWeakEquivalence_discrete (discreteMap φ) hφ)).1
    (e'.symm ▸ hf)

variable {W P Q Z : SSet.{0}}

/-- The first and second component of a point of a homotopy fibre product. -/
def hofibPair [SSet.KanComplex Z] (f : P ⟶ Z) (g : Q ⟶ Z) :
    homotopyFiberProduct f g ⟶ P ⊗ Q where
  app _ := ↾fun s ↦ (s.fst, s.snd)
  naturality _ _ _ := rfl

/-- A homotopy pullback over a contractible base is a product. -/
theorem IsHomotopyPullback.isWeakEquivalence_lift [SSet.KanComplex Z] [SSet.KanComplex P]
    [SSet.KanComplex Q] {f : P ⟶ Z} {g : Q ⟶ Z} {p : W ⟶ P} {q : W ⟶ Q} {w : p ≫ f = q ≫ g}
    (h : IsHomotopyPullback p q w) (hZ : IsWeakEquivalence (toPoint Z)) :
    IsWeakEquivalence (lift p q) := by
  have : SSet.KanComplex (discreteSSet PUnit) := kanComplex_discreteSSet _
  have u : ∀ {A : SSet.{0}} (a b : A ⟶ discreteSSet PUnit), a = b := fun _ _ ↦
    discreteSSet_hom_ext fun _ ↦ rfl
  let M := hofibMap (f := f) (g := g) (f' := toPoint P) (g' := toPoint Q) (a := 𝟙 P) (b := 𝟙 Q)
    (c := toPoint Z) (u _ _) (u _ _)
  have : IsIso (hofibPair (toPoint P) (toPoint Q)) := by
    have : ∀ l, IsIso ((hofibPair (toPoint P) (toPoint Q)).app l) := fun l ↦
      (isIso_iff_bijective _).2 ⟨fun s t e ↦ HomotopyFiberProductSimplex.ext
        (congrArg Prod.fst e) (congrArg Prod.snd e) (u _ _),
        fun z ↦ ⟨⟨z.1, z.2, toPoint _, u _ _, u _ _⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have e : homotopyFiberProduct.lift p q w ≫ M ≫ hofibPair _ _ = lift p q :=
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ rfl
  rw [← e]
  exact IsWeakEquivalence.comp h ((isWeakEquivalence_hofibMap _ _ (IsWeakEquivalence.id _)
    (IsWeakEquivalence.id _) hZ).comp (IsWeakEquivalence.of_isIso _))

/-- A homotopy pullback of homotopy discrete spaces over a contractible space is homotopy
discrete, with the pairs of components as components. -/
theorem IsHomotopyPullback.isHomotopyDiscrete [SSet.KanComplex Z] [SSet.KanComplex P]
    [SSet.KanComplex Q] {f : P ⟶ Z} {g : Q ⟶ Z} {p : W ⟶ P} {q : W ⟶ Q} {w : p ≫ f = q ≫ g}
    (h : IsHomotopyPullback p q w) (hZ : IsWeakEquivalence (toPoint Z))
    (hP : IsHomotopyDiscrete P) (hQ : IsHomotopyDiscrete Q) :
    IsHomotopyDiscrete W ∧
      Function.Bijective fun c : SSet.π₀ W ↦ (SSet.mapπ₀ p c, SSet.mapπ₀ q c) := by
  let φ : SSet.π₀ W → SSet.π₀ P × SSet.π₀ Q := fun c ↦ (SSet.mapπ₀ p c, SSet.mapπ₀ q c)
  let pair : discreteSSet (SSet.π₀ P) ⊗ discreteSSet (SSet.π₀ Q) ⟶
      discreteSSet (SSet.π₀ P × SSet.π₀ Q) :=
    { app := fun _ ↦ ↾fun z ↦ z
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso pair := by
    have : ∀ l, IsIso (pair.app l) := fun l ↦
      (isIso_iff_bijective _).2 Function.bijective_id
    exact NatIso.isIso_of_isIso_app _
  have e : toDiscrete φ =
      lift p q ≫ (toDiscrete (X := P) id ⊗ₘ toDiscrete (X := Q) id) ≫ pair :=
    discreteSSet_hom_ext fun x ↦ (toDiscrete_app_zero φ x).trans (Prod.ext
      ((SSet.mapπ₀_mk p x).trans (toDiscrete_app_zero id _).symm)
      ((SSet.mapπ₀_mk q x).trans (toDiscrete_app_zero id _).symm))
  have hφ : IsWeakEquivalence (toDiscrete φ) := e ▸ (h.isWeakEquivalence_lift hZ).comp
    ((hP.toDiscrete_id.tensorHom hQ.toDiscrete_id).comp (IsWeakEquivalence.of_isIso _))
  exact ⟨⟨_, _, hφ⟩, bijective_of_isWeakEquivalence_toDiscrete φ hφ⟩

/-- A contractible space is homotopy discrete with one component. -/
theorem isHomotopyDiscrete_of_contractible {S : SSet.{0}} (hS : IsWeakEquivalence (toPoint S)) :
    IsHomotopyDiscrete S ∧ Subsingleton (SSet.π₀ S) ∧ Nonempty (SSet.π₀ S) := by
  have e : toDiscrete (X := S) (fun _ ↦ PUnit.unit) = toPoint S :=
    discreteSSet_hom_ext fun _ ↦ rfl
  have hb := bijective_of_isWeakEquivalence_toDiscrete _ (e.symm ▸ hS)
  exact ⟨⟨_, _, hS⟩, ⟨fun a b ↦ hb.1 rfl⟩, ⟨(hb.2 PUnit.unit).choose⟩⟩

/-- Over a contractible base a fibre of a fibration is weakly equivalent to the total space. -/
theorem isWeakEquivalence_preimage_ι {A B : SSet.{0}} [SSet.KanComplex B] (p : A ⟶ B)
    [Fibration p] (hB : IsWeakEquivalence (toPoint B)) (b : B _⦋0⦌) :
    IsWeakEquivalence ((SSet.Subcomplex.ofSimplex b).preimage p).ι := by
  have : SSet.KanComplex (discreteSSet PUnit) := kanComplex_discreteSSet _
  let c : discreteSSet PUnit ⟶ B :=
    SSet.const b
  have hc : IsWeakEquivalence c := by
    refine (IsWeakEquivalence.comp_iff_left hB).1 ?_
    rw [show c ≫ toPoint B = 𝟙 _ from discreteSSet_hom_ext fun _ ↦ rfl]
    exact IsWeakEquivalence.id _
  have mem : ∀ {l} (σ : B.obj l),
      σ ∈ (SSet.Subcomplex.ofSimplex b).obj l ↔ σ = c.app l PUnit.unit := by
    intro l σ
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
    exact ⟨fun ⟨f, hf⟩ ↦ hf.symm.trans
      (congrArg (fun g : l.unop ⟶ ⦋0⦌ ↦ B.map g.op b) (Subsingleton.elim _ _)),
      fun h ↦ ⟨SimplexCategory.const _ _ 0, h.symm⟩⟩
  refine IsWeakEquivalence.of_isPullback hc (p := p) (c := toPoint _) ?_
  refine IsPullback.of_forall_isPullback_app fun l ↦
    (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun x ↦ (mem _).1 x.2
  · rintro s t ⟨hst, -⟩
    exact Subtype.ext hst
  · intro σ t h
    exact ⟨⟨σ, (mem _).2 h⟩, rfl, rfl⟩

end Canon
