import Canon.Lemmas.Supergeometry.FunctionsTopology.OpenPart
import Canon.Lemmas.Supergeometry.FunctionsSheaf.Basic
import Canon.Lemmas.Supergeometry.LocalSections
import Canon.Lemmas.Supergeometry.TwistSections

/-!
# The topology of the sections of the twist

The sections of the twist over an open set carry the coarsest topology for which their coefficients
are continuous.

## Main results

* `Supermanifold.OddFamily.TwistSection.isClosedEmbedding_coeffs`: the sections are a closed
  subspace of the space of all coefficients.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

variable {S T T' : Supermanifold.{u}}

theorem Hom.continuous_pullTo (f : Hom T S) {U : Opens S.space} {V : Opens T.space}
    (h : V ≤ Opens.comap f.toContinuousMap U) :
    Continuous[functionsTopology S U, functionsTopology T V] (f.pullTo h) :=
  let := functionsTopology S U
  ((functionsSheaf T).continuous_restrict h).comp (f.continuous_pullback U)

/-- A map to the functions is continuous if it is so near every point. -/
theorem continuous_of_onGlobal_incl {X : Type*} [TopologicalSpace X] {f : X → T.functions ⊤}
    (h : ∀ t, ∃ O : Opens T.space, t ∈ O ∧
      Continuous[_, functionsTopology (T.sub O) ⊤] fun x => (T.incl O).onGlobal (f x)) :
    Continuous[_, functionsTopology T ⊤] f :=
  (functionsSheaf T).continuous_of_near fun t _ => by
    obtain ⟨O, ht, hO⟩ := h t
    rw [functionsTopology_sub] at hO
    exact ⟨subImage (⊤ : Opens O), le_top, ⟨⟨t, ht⟩, trivial, rfl⟩,
      (congrArg (Continuous[_, functionsTopology T _])
        (funext fun x => incl_onGlobal O (f x))).mp hO⟩

namespace OddFamily.TwistSection

variable {U V : Opens S.space} {n : ℤ} {Y : OddFamily S} {k : ℕ}

instance : Module ℝ (Y.TwistSection n U) :=
  Module.compHom _ (algebraMap ℝ (S.functions U))

/-- The coarsest topology for which the coefficients are continuous. -/
instance : TopologicalSpace (Y.TwistSection n U) :=
  ⨅ (T : Supermanifold.{u}) (k : ℕ) (φ : Y.Frame T k) (h : φ.IsOver U),
    (functionsTopology T ⊤).induced fun s => s.coeff φ h

/-- All coefficients of a section. -/
def coeffs (n : ℤ) (Y : OddFamily S) (U : Opens S.space) : Y.TwistSection n U →ₗ[ℝ]
    ∀ i : Σ (T : Supermanifold.{u}) (k : ℕ), {φ : Y.Frame T k // φ.IsOver U},
      (functionsSheaf i.1).sections ⊤ where
  toFun s i := s.coeff i.2.2.1 i.2.2.2
  map_add' _ _ := rfl
  map_smul' r _ := funext fun i => (congrArg (· * _)
    ((i.2.2.1.base.pullTo i.2.2.2).toAlgHom.commutes r)).trans (Algebra.smul_def r _).symm

theorem isInducing_coeffs : IsInducing (coeffs n Y U) := ⟨by
  refine Eq.trans ?_ (induced_iInf.trans (iInf_congr fun i => induced_compose)).symm
  rw [iInf_sigma]
  refine iInf_congr fun T => ?_
  rw [iInf_sigma]
  refine iInf_congr fun k => ?_
  rw [iInf_subtype]
  rfl⟩

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Y.TwistSection n U} :
    Continuous f ↔ ∀ {T : Supermanifold.{u}} {k : ℕ} (φ : Y.Frame T k) (h : φ.IsOver U),
      Continuous[_, functionsTopology T ⊤] fun x => (f x).coeff φ h :=
  isInducing_coeffs.continuous_iff.trans <| continuous_pi_iff.trans
    ⟨fun h _ _ φ hφ => h ⟨_, _, φ, hφ⟩, fun h i => h i.2.2.1 i.2.2.2⟩

theorem continuous_coeff (φ : Y.Frame T k) (h : φ.IsOver U) :
    Continuous[_, functionsTopology T ⊤] fun s : Y.TwistSection n U => s.coeff φ h :=
  continuous_iff.1 continuous_id φ h

/-- The sections are a closed subspace of the space of all coefficients. -/
theorem isClosedEmbedding_coeffs : IsClosedEmbedding (coeffs n Y U) := by
  refine ⟨⟨isInducing_coeffs, fun s s' h => ext fun φ hφ => congrFun h ⟨_, _, φ, hφ⟩⟩, ?_⟩
  have h : range (coeffs n Y U) = ⋂ (T : Supermanifold.{u}) (T' : Supermanifold.{u}) (k : ℕ)
      (φ : Y.Frame T k) (φ' : Y.Frame T' k) (f : Hom T' T) (σ : Equiv.Perm (Fin k))
      (e : Fin k → Isometry f (line T') (line T)) (_ : φ'.base = φ.base.comp f)
      (_ : ∀ i, (φ'.map i).map = (φ.map (σ i)).map.comp (e i).map) (h : φ.IsOver U)
      (h' : φ'.IsOver U), {c | c ⟨T', k, φ', h'⟩ =
        multiplier n σ e * f.onGlobal (c ⟨T, k, φ, h⟩)} := by
    ext c
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨s, hs⟩ => hs ▸ fun _ _ _ φ φ' f σ e hb he h h' =>
      s.coeff_change φ φ' f σ e hb he h h', fun h => ⟨⟨fun φ hφ => c ⟨_, _, φ, hφ⟩, h _ _ _⟩, rfl⟩⟩
  rw [h]
  let (T : Supermanifold.{u}) := functionsTopology T ⊤
  have (T : Supermanifold.{u}) := t2Space_functions (S := T) ⊤
  exact isClosed_iInter fun T => isClosed_iInter fun T' => isClosed_iInter fun k =>
    isClosed_iInter fun φ => isClosed_iInter fun φ' => isClosed_iInter fun f =>
    isClosed_iInter fun σ => isClosed_iInter fun e => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun h => isClosed_iInter fun h' =>
    isClosed_eq (continuous_apply _) ((continuous_mul_functions _).comp
      (continuous_const.prodMk ((f.continuous_pullTo _).comp (continuous_apply _))))

instance : IsTopologicalAddGroup (Y.TwistSection n U) :=
  isInducing_coeffs.topologicalAddGroup _

instance : T2Space (Y.TwistSection n U) :=
  isClosedEmbedding_coeffs.isEmbedding.t2Space

instance : LocallyConvexSpace ℝ (Y.TwistSection n U) :=
  isInducing_coeffs.locallyConvexSpace

instance : ContinuousSMul ℝ (Y.TwistSection n U) :=
  isInducing_coeffs.continuousSMul continuous_id (map_smul _ _ _)

/-- Sets identified with the sections are complete. -/
theorem completeSpace_of_equiv {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] (e : X ≃L[ℝ] Y.TwistSection n U) :
    @CompleteSpace X (IsTopologicalAddGroup.rightUniformSpace X) := by
  let := IsTopologicalAddGroup.rightUniformSpace X
  have := isUniformAddGroup_of_addCommGroup (G := X)
  have h : IsClosedEmbedding (coeffs n Y U ∘ₗ e.toLinearMap) :=
    isClosedEmbedding_coeffs.comp e.toHomeomorph.isClosedEmbedding
  exact (AddMonoidHom.isUniformInducing_of_isInducing h.isInducing).completeSpace
    h.isClosed_range.isComplete

theorem continuous_smul (U : Opens S.space) :
    @Continuous _ _ (@instTopologicalSpaceProd _ _ (functionsTopology S U) inferInstance) _
      fun p : S.functions U × Y.TwistSection n U => p.1 • p.2 := by
  let (T : Supermanifold.{u}) (V : Opens T.space) := functionsTopology T V
  exact continuous_iff.2 fun φ h => (continuous_mul_functions _).comp
    (((φ.base.continuous_pullTo h).comp continuous_fst).prodMk
      ((continuous_coeff φ h).comp continuous_snd))

theorem continuous_parity : Continuous (parity (Y := Y) (n := n) (U := U)) :=
  continuous_iff.2 fun {T k} φ h => by
    let := functionsTopology T ⊤
    exact (continuous_mul_functions _).comp (continuous_const.prodMk
      ((continuous_parity_functions _).comp (continuous_coeff φ h)))

theorem continuous_restrict (h : U ≤ V) : Continuous (restrict (Y := Y) (n := n) h) :=
  continuous_iff.2 fun φ _ => continuous_coeff φ _

theorem isInducing_restrict {ι : Type u} (U : ι → Opens S.space) :
    IsInducing fun (s : Y.TwistSection n (iSup U)) i => s.restrict (le_iSup U i) := by
  let r (s : Y.TwistSection n (iSup U)) i := s.restrict (le_iSup U i)
  have hr : Continuous r := continuous_pi fun i => continuous_restrict _
  refine ⟨le_antisymm hr.le_induced (continuous_id_iff_le.1 ?_)⟩
  let := TopologicalSpace.induced r inferInstance
  refine continuous_iff.2 fun {T k} φ h => continuous_of_onGlobal_incl fun t => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (h (x := t) trivial)
  let O := Opens.comap φ.base.toContinuousMap (U i)
  have h₁ : (φ.comp (T.incl O)).IsOver (U i) := fun x _ => x.2
  have h₂ : (φ.comp (T.incl O)).IsOver (iSup U) := fun x _ => h (x := x.1) trivial
  refine ⟨O, hi, ?_⟩
  let := functionsTopology (T.sub O) ⊤
  simp only [← coeff_comp _ φ _ h h₂]
  exact (continuous_coeff (φ.comp (T.incl O)) h₁).comp
    (continuous_pi_iff.1 (continuous_induced_dom (f := r)) i)

end OddFamily.TwistSection

end Supermanifold

end
