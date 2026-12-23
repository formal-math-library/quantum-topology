/-
Presentations of sections after gluing maps as gluings with one more sphere.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral
import Canon.Lemmas.StableMappingClass.Recon.Assembly.GlueGraph
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPresentations
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionPattern

/-!
# Presentations for the squares of sections and gluings

A map which glues the curves its points stand for has a gluing presentation.  A section after such
a map glues the same curves and a sphere with three points, along one more join; so in particular
the section itself is presented, the charts of the sphere being points and its group trivial.

## Main results

* `StableMappingClass.Recon.exists_gluingPresentation_of_gluings`.
* `StableMappingClass.Recon.exists_gluingPresentation_section_comp`: a section after gluing.
* `StableMappingClass.Recon.exists_gluingPresentation_section`: a section.
-/

open Function Set Topology
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {g n m d : ℕ} {X Y P Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Z]

/-- **A map gluing the curves its points stand for is presented.** -/
theorem exists_gluingPresentation_of_gluings (eY : Y ≃ₜ StableNodalCurve.Moduli g n) {wX : X → ℕ}
    {chartX : X → OrbifoldChart d X} (f : C(X, Y)) {ι : Type} [Fintype ι] {gs ns : ι → ℕ}
    (joins : Set (Sym2 (Σ v, Fin (ns v)))) (leg : Fin n → Σ v, Fin (ns v))
    {point : (∀ v, StableNodalCurve.Moduli (gs v) (ns v)) → X}
    (hX : ClassProduct wX chartX gs ns point)
    (hglue : ∀ Cs : ∀ v, StableNodalCurve (gs v) (ns v), ∃ C, C.IsGluing Cs joins leg ∧
      eY (f (point fun v => .mk (Cs v))) = .mk C) :
    ∃ F : GluingPresentation eY wX chartX f, F.joins.ncard = joins.ncard :=
  ⟨{ ι := ι, gs := gs, ns := ns, joins := joins, leg := leg, point := point,
     exists_chart := hX.exists_chart, weight_point := hX.weight_point,
     apply_eq := fun C' Cs h' => by
      obtain ⟨C, hC, he⟩ := hglue Cs
      exact he.trans (mk_eq_of_isGluing hC h' fun _ => rfl)
     exists_eq := fun x => by
      obtain ⟨p, rfl⟩ := hX.surjective x
      choose Cs hCs using fun v => exists_mk_eq (p v)
      obtain ⟨C, hC, -⟩ := hglue Cs
      exact ⟨C, Cs, hC, congrArg point (funext hCs)⟩ }, rfl⟩

/-! ### A section after gluing -/

variable {ι : Type} {gs ns : ι → ℕ}

/-- A number for each piece and one for the sphere. -/
def withSphere (f : ι → ℕ) (a : ℕ) : (Σ k : Bool, cond k (Fin 1) ι) → ℕ
  | ⟨false, v⟩ => f v
  | ⟨true, _⟩ => a

/-- Forgetting the sphere, whose charts are points. -/
def sphereCoord (gs ns : ι → ℕ) :
    (∀ p : Σ k : Bool, cond k (Fin 1) ι,
        Fin (3 * withSphere gs 0 p + withSphere ns 3 p - 3) → ℂ) ≃ₗ[ℂ]
      ∀ v, Fin (3 * gs v + ns v - 3) → ℂ where
  toFun w v := w ⟨false, v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u p := match p with
    | ⟨false, v⟩ => u v
    | ⟨true, _⟩ => 0
  left_inv _ := funext fun p => match p with
    | ⟨false, _⟩ => rfl
    | ⟨true, _⟩ => funext fun j => absurd j.isLt (Nat.not_lt_zero _)
  right_inv _ := rfl

/-- Points standing for curves stand for the curves and a sphere. -/
private theorem classProduct_withSphere [Fintype ι] [∀ k : Bool, Fintype (cond k (Fin 1) ι)]
    {wZ : Z → ℕ} {chartZ : Z → OrbifoldChart d Z}
    {point : (∀ v, StableNodalCurve.Moduli (gs v) (ns v)) → Z}
    (hZ : ClassProduct wZ chartZ gs ns point) :
    ClassProduct wZ chartZ (withSphere gs 0) (withSphere ns 3)
      (fun x : ∀ p : Σ k : Bool, cond k (Fin 1) ι,
          StableNodalCurve.Moduli (withSphere gs 0 p) (withSphere ns 3 p) =>
        point fun v => x ⟨false, v⟩) where
  surjective z := by
    obtain ⟨x, rfl⟩ := hZ.surjective z
    obtain ⟨S, -⟩ := exists_threePointedSphere
    exact ⟨fun p => match p with
      | ⟨false, v⟩ => x v
      | ⟨true, _⟩ => .mk S, rfl⟩
  exists_chart c' hc := by
    obtain ⟨cZ, lZ, hcZ, hlZ⟩ :=
      hZ.exists_chart (fun v => c' ⟨false, v⟩) fun v => hc ⟨false, v⟩
    exact ⟨cZ, (sphereCoord gs ns).toContinuousLinearEquiv.trans lZ, hcZ,
      fun w hw => hlZ _ fun v => hw ⟨false, v⟩⟩
  weight_point Cs := by
    rw [Fintype.prod_sigma, Fintype.prod_bool]
    refine (hZ.weight_point fun v => Cs ⟨false, v⟩).trans ?_
    have h1 : ∀ v : Fin 1, Nat.card (automorphisms (Cs ⟨true, v⟩)) = 1 := fun v =>
      (automorphismCount_eq_card (smooth_of_zero_three (Cs ⟨true, v⟩)).1).symm.trans
        (automorphismCount_zero_three _)
    refine ((congrArg (· * _) (Finset.prod_eq_one fun v _ => h1 v)).trans ?_).symm
    rw [one_mul]
    congr 1
    exact congrArg (fun i => @Finset.univ _ i) (Subsingleton.elim _ _)

/-- The labels of the two stages. -/
private def stageLeg (leg : Fin (m + 1) → Σ v, Fin (ns v)) : ∀ k : Bool, Fin (cond k 3 (m + 1)) →
    Σ v : cond k (Fin 1) ι, Fin (withSphere ns 3 (Equiv.refl _ ⟨k, v⟩)) := fun k =>
  Bool.rec (motive := fun k => Fin (cond k 3 (m + 1)) →
    Σ v : cond k (Fin 1) ι, Fin (withSphere ns 3 (Equiv.refl _ ⟨k, v⟩)))
    leg (fun j => ⟨(0 : Fin 1), j⟩) k

/-- The joins of the pieces, and the join of the sphere. -/
private def sphereJoins (joins : Set (Sym2 (Σ v, Fin (ns v))))
    (leg : Fin (m + 1) → Σ v, Fin (ns v)) (i : Fin (m + 1)) :
    Set (Sym2 (Σ p : Σ k : Bool, cond k (Fin 1) ι, Fin (withSphere ns 3 p))) :=
  Sym2.map (fun p : Σ v, Fin (ns v) => ⟨⟨false, p.1⟩, p.2⟩) '' joins ∪
    {s(⟨⟨false, (leg i).1⟩, (leg i).2⟩, ⟨⟨true, (0 : Fin 1)⟩, (2 : Fin 3)⟩)}

/-- A section after gluing glues with a sphere. -/
private theorem isGluing_withSphere {Cs : ∀ p : Σ k : Bool, cond k (Fin 1) ι,
      StableNodalCurve (withSphere gs 0 p) (withSphere ns 3 p)}
    {joins : Set (Sym2 (Σ v, Fin (ns v)))} {leg : Fin (m + 1) → Σ v, Fin (ns v)}
    {G : StableNodalCurve g (m + 1)} {C : StableNodalCurve g (m + 2)} {i : Fin (m + 1)}
    (hG : G.IsGluing (fun v => Cs ⟨false, v⟩) joins leg)
    (hC : C.IsGluing (twoPieces G (Cs ⟨true, (0 : Fin 1)⟩)) {s(⟨false, i⟩, ⟨true, (2 : Fin 3)⟩)}
      (sectionLeg i)) :
    C.IsGluing Cs (sphereJoins joins leg i)
      (stageLabel (Equiv.refl _) (stageLeg leg) ∘ sectionLeg i) := by
  let J : ∀ k : Bool,
      Set (Sym2 (Σ v : cond k (Fin 1) ι, Fin (withSphere ns 3 (Equiv.refl _ ⟨k, v⟩)))) :=
    fun k => Bool.rec (motive := fun k =>
      Set (Sym2 (Σ v : cond k (Fin 1) ι, Fin (withSphere ns 3 (Equiv.refl _ ⟨k, v⟩))))) joins ∅ k
  have hD : ∀ k, (twoPieces G (Cs ⟨true, (0 : Fin 1)⟩) k).IsGluing
      (fun v : cond k (Fin 1) ι => Cs (Equiv.refl _ ⟨k, v⟩)) (J k) (stageLeg leg k) := by
    rintro (_ | _)
    · exact hG
    · have e : (fun v : Fin 1 => Cs ⟨true, v⟩) = fun _ => Cs ⟨true, (0 : Fin 1)⟩ :=
        funext fun v => match v with
          | ⟨0, _⟩ => rfl
      change StableNodalCurve.IsGluing _ (fun v : Fin 1 => Cs ⟨true, v⟩) ∅ _
      rw [e]
      exact isGluing_self _
  convert isGluing_comp (Equiv.refl _) hC hD using 1
  · rw [sphereJoins, image_singleton, Sym2.map_mk]
    congr 1
    ext z
    simp only [mem_iUnion, Bool.exists_bool]
    refine ⟨fun hz => Or.inl hz, ?_⟩
    rintro (hz | ⟨_, h, -⟩)
    exacts [hz, h.elim]
  · rfl

/-- **A section after a gluing is presented**, with one join more. -/
theorem exists_gluingPresentation_section_comp [Fintype ι]
    (eY : Y ≃ₜ StableNodalCurve.Moduli g (m + 2)) (eP : P ≃ₜ StableNodalCurve.Moduli g (m + 1))
    (i : Fin (m + 1)) {q₀ : StableNodalCurve.Moduli 0 3} (sec : C(P, Y))
    (hsec : ∀ x, eY (sec x) = moduliSection g i q₀ (eP x))
    {wZ : Z → ℕ} {chartZ : Z → OrbifoldChart d Z} (η : C(Z, P))
    (joins : Set (Sym2 (Σ v, Fin (ns v)))) (leg : Fin (m + 1) → Σ v, Fin (ns v))
    {point : (∀ v, StableNodalCurve.Moduli (gs v) (ns v)) → Z}
    (hZ : ClassProduct wZ chartZ gs ns point)
    (hglue : ∀ Cs : ∀ v, StableNodalCurve (gs v) (ns v), ∃ G, G.IsGluing Cs joins leg ∧
      eP (η (point fun v => .mk (Cs v))) = .mk G) :
    ∃ Q : GluingPresentation eY wZ chartZ (sec.comp η), Q.joins.ncard = joins.ncard + 1 := by
  have : ∀ k : Bool, Fintype (cond k (Fin 1) ι) := fun k => by
    cases k
    exacts [inferInstanceAs (Fintype ι), inferInstanceAs (Fintype (Fin 1))]
  have := subsingleton_moduli_zero_three
  obtain ⟨Q, hQ⟩ := exists_gluingPresentation_of_gluings eY (sec.comp η)
    (sphereJoins joins leg i) (stageLabel (Equiv.refl _) (stageLeg leg) ∘ sectionLeg i)
    (classProduct_withSphere hZ)
    fun Cs => by
      obtain ⟨G, hG, he⟩ := hglue fun v => Cs ⟨false, v⟩
      obtain ⟨C, hC⟩ := exists_mk_eq (moduliSection g i q₀ (.mk G))
      refine ⟨C, isGluing_withSphere hG
        ((moduliSection_mk_eq_iff i (Cs ⟨true, (0 : Fin 1)⟩) G C).1 ?_), ?_⟩
      · rw [Subsingleton.elim (StableNodalCurve.Moduli.mk (Cs ⟨true, (0 : Fin 1)⟩) :
          StableNodalCurve.Moduli 0 3) q₀, hC]
      · refine (hsec _).trans ?_
        exact (congrArg (moduliSection g i q₀) he).trans hC.symm
  refine ⟨Q, hQ.trans ?_⟩
  rw [sphereJoins, union_singleton, ncard_insert_of_notMem ?_ ((toFinite joins).image _),
    ncard_image_of_injective _ (Sym2.map.injective fun p p' h => ?_)]
  · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    exact Sigma.ext (eq_of_heq (Sigma.mk.inj_iff.1 h₁).2) h₂
  · rintro ⟨z, -, hz⟩
    obtain ⟨p, -, hp⟩ := Sym2.mem_map.1 (hz ▸ Sym2.mem_mk_right _ _)
    exact Bool.false_ne_true (congrArg (fun q : Σ p : Σ k : Bool, cond k (Fin 1) ι,
      Fin (withSphere ns 3 p) => q.1.1) hp)

/-- **A section is presented**, with one join. -/
theorem exists_gluingPresentation_section (eY : Y ≃ₜ StableNodalCurve.Moduli g (m + 2))
    (eP : P ≃ₜ StableNodalCurve.Moduli g (m + 1)) (i : Fin (m + 1))
    {q₀ : StableNodalCurve.Moduli 0 3} (sec : C(P, Y))
    (hsec : ∀ x, eY (sec x) = moduliSection g i q₀ (eP x)) {wP : P → ℕ}
    {chartP : P → OrbifoldChart (3 * g + (m + 1) - 3) P}
    (hP : ∀ c, IsFamilyChart c → (c.mapHomeomorph eP.symm).IsChartOf wP chartP) :
    ∃ F : GluingPresentation eY wP chartP sec, F.joins.ncard = 1 := by
  obtain ⟨Q, hQ⟩ := exists_gluingPresentation_section_comp eY eP i sec hsec (ι := Unit)
    (gs := fun _ => g) (ns := fun _ => m + 1) (ContinuousMap.id P) ∅ (fun j => ⟨(), j⟩)
    (ClassProduct.single eP hP)
    fun Cs => by
      obtain ⟨G, hG⟩ := exists_isGluing (isGluingPattern_relabel g (1 : Equiv.Perm (Fin (m + 1))))
        Cs
      refine ⟨G, hG, ?_⟩
      rw [ContinuousMap.id_apply, Homeomorph.apply_symm_apply]
      exact (relabelMap_one (.mk (Cs ()))).symm.trans
        (relabelMap_eq (σ := (1 : Equiv.Perm (Fin (m + 1)))) hG)
  exact ⟨Q, hQ.trans (by simp)⟩

end StableMappingClass.Recon
