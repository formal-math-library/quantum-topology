import Canon.NumberTheory.Automorphic.RelativeTraceFormula.Orbit
import Canon.NT.Witnesses.AlgebraicGeometry.Group.Reductive.QuasiSplit
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.Basic

universe u

open CategoryTheory MeasureTheory MeasureTheory.Measure TensorProduct Topology

noncomputable section

namespace AlgebraicGroup.Sanity

theorem twisted_smul {H Γ : Type*} [Group H] [Group Γ] (ι : H →* Γ × Γ) (h : H) (g : Γ) :
    letI := ι.twistedMulAction
    h • g = (ι h).1 * g * (ι h).2⁻¹ := rfl

/-- In the group case on `S₃`, the 3-cycle acts on `(0 1)` by conjugation, giving `(1 2)`.
Catches: a one-sided action (ι_l only) or ι_r(h) without the inverse. Catalogue:
nt-con-twisted-action-of-h-g-x-g-on-g. -/
theorem twisted_diag_perm :
    ((MonoidHom.id (Equiv.Perm (Fin 3))).prod (MonoidHom.id _)).twistedMulAction.toSMul.smul
      (finRotate 3) (Equiv.swap 0 1) = Equiv.swap 1 2 := by
  decide

/-- Through `ι = (1, id)` the action is right translation by the inverse: `h · 1 = h⁻¹`.
Catches: M1 (ι_l, ι_r swapped: h · 1 = h, not h⁻¹). Catalogue:
nt-con-twisted-action-of-h-g-x-g-on-g. -/
theorem twisted_right_inv {Γ : Type*} [Group Γ] (h : Γ) :
    ((1 : Γ →* Γ).prod (MonoidHom.id Γ)).twistedMulAction.toSMul.smul h 1 = h⁻¹ :=
  show 1 * 1 * h⁻¹ = h⁻¹ by simp

variable {F : Type u} [Field F]

/-- The trivial morphism `H ⟶ G`, `h ↦ 1`. -/
def trivialHom (H G : CommAlgCat.{u} F ⥤ GrpCat.{u}) : H ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := by ext; simp

variable {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}

@[simp] theorem trivialHom_apply (H : CommAlgCat.{u} F ⥤ GrpCat.{u}) (S : CommAlgCat.{u} F)
    (h : H.obj S) : ((trivialHom H G).app S).hom h = 1 := rfl

@[simp] theorem map_id_apply {R : CommAlgCat.{u} F} (γ : G.obj R) : (G.map (𝟙 R)).hom γ = γ := by
  simp

/-- The diagonal embedding is the pair `(𝟙, 𝟙)` of the group case.
Catches a definition with the diagonal g ↦ (g, 1). Catalogue: nt-con-diagonal-embedding. -/
theorem pairHom_id_eq_diagonal (R : CommAlgCat.{u} F) :
    pairHom (𝟙 G) (𝟙 G) R = diagonal R := rfl

/-- The diagonal embedding is `g ↦ (g, g)`.
Catches a diagonal `g ↦ (g, 1)`. Catalogue: nt-con-diagonal-embedding. -/
theorem diagonal_apply {R : CommAlgCat.{u} F} (g : G.obj R) : diagonal R g = (g, g) := rfl

/-- The diagonal embedding is injective.
Catches: a diagonal through a non-injective map (g ↦ (1, 1)). Catalogue:
nt-con-diagonal-embedding. -/
theorem diagonal_injective (R : CommAlgCat.{u} F) : Function.Injective (diagonal (G := G) R) :=
  fun _ _ h => congrArg Prod.fst h

/-- Under the translation pair `(𝟙, 1)`, `h ↦ (ι_l(h), ι_r(h)) = (h, 1)`: the left factor is `ι_l`.
Catches a `pairHom` with the factors swapped, which gives `(1, h)`.
Catalogue: nt-con-twisted-action-of-h-g-x-g-on-g. -/
theorem pairHom_translation (R : CommAlgCat.{u} F) (h : G.obj R) :
    pairHom (𝟙 G) (trivialHom G G) R h = (h, 1) := rfl

/-- `(𝟙, 𝟙)` is the group case.
Catches: a group case that asks ι_l ≠ ι_r or excludes the identity pair. Catalogue:
nt-not-the-group-case-h-delta-g-g-x-g. -/
theorem isGroupCase_id : IsGroupCase (𝟙 G) (𝟙 G) := ⟨inferInstance, rfl⟩

/-- The translation action `(𝟙, 1)` is not the group case once some `G(R)` is nontrivial.
Catches a definition of IsGroupCase without ι_l = ι_r. Catalogue: nt-not-the-group-case-h-delta-g-g-x-g. -/
theorem not_isGroupCase_translation (R : CommAlgCat.{u} F) [Nontrivial (G.obj R)] :
    ¬ IsGroupCase (𝟙 G) (trivialHom G G) := by
  rintro ⟨-, h⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : G.obj R)
  exact hx (by simpa using congr_arg (fun t : G ⟶ G => (t.app R).hom x) h)

/-- In the group case the orbit `O(γ)(R)` is the conjugacy class of `γ`.
Catches a definition taking the orbit of the left action through ι_l only. Catalogue: nt-con-orbit. -/
theorem relOrbit_groupCase {R : CommAlgCat.{u} F} (γ : G.obj R) :
    relOrbit (𝟙 G) (𝟙 G) γ (𝟙 R) = {g | IsConj γ g} := by
  ext g
  simp only [relOrbit, MulAction.mem_orbit_iff, twisted_smul, Set.mem_ofPred_eq, isConj_iff,
    map_id_apply]
  rfl

/-- In the group case the orbit `O(γ)(S)` is the conjugacy class of `γ_S`. -/
theorem relOrbit_groupCase_map {R S : CommAlgCat.{u} F} (γ : G.obj R) (f : R ⟶ S) :
    relOrbit (𝟙 G) (𝟙 G) γ f = {g | IsConj ((G.map f).hom γ) g} := by
  ext g
  simp only [relOrbit, MulAction.mem_orbit_iff, twisted_smul, Set.mem_ofPred_eq, isConj_iff]
  rfl

/-- In the group case the stabilizer `H_γ(R)` is the centralizer of `γ`.
Catches a stabilizer of the left action through ι_l only. Catalogue: nt-con-stabilizer. -/
theorem relStabilizer_groupCase {R : CommAlgCat.{u} F} (γ : G.obj R) :
    relStabilizer (𝟙 G) (𝟙 G) γ (𝟙 R) = Subgroup.centralizer {γ} := by
  ext h
  simp only [relStabilizer, MulAction.mem_stabilizer_iff, twisted_smul, map_id_apply,
    Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  change h * γ * h⁻¹ = γ ↔ _
  rw [mul_inv_eq_iff_eq_mul]
  exact eq_comm

/-- Under the translation action, the stabilizer of every point is trivial.
Catches: a stabilizer that is all of H (the kernel of ι). Catalogue: nt-con-stabilizer. -/
theorem relStabilizer_translation {R : CommAlgCat.{u} F} (γ : G.obj R) (S : CommAlgCat.{u} F)
    (f : R ⟶ S) : relStabilizer (𝟙 G) (trivialHom G G) γ f = ⊥ := by
  ext h
  simp only [relStabilizer, MulAction.mem_stabilizer_iff, twisted_smul, Subgroup.mem_bot]
  simp [pairHom]

/-- Under the translation action `h · g = h g` the orbit of every point is everything.
Catches an orbit in G(R), not in G(S) after base change. Catalogue: nt-con-orbit. -/
theorem relOrbit_translation {R : CommAlgCat.{u} F} (γ : G.obj R) (S : CommAlgCat.{u} F)
    (f : R ⟶ S) : relOrbit (𝟙 G) (trivialHom G G) γ f = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ⟨x * ((G.map f).hom γ)⁻¹, ?_⟩
  change (NatTrans.app (𝟙 G) S).hom (x * ((G.map f).hom γ)⁻¹) * (G.map f).hom γ *
    (((trivialHom G G).app S).hom (x * ((G.map f).hom γ)⁻¹))⁻¹ = x
  simp

/-- Under the (transitive) translation action there is a single relative class.
Catches: a quotient by the trivial relation (G(R) itself). Catalogue: nt-def-relative-class. -/
theorem relClass_translation_subsingleton (R : CommAlgCat.{u} F) :
    Subsingleton (RelClass (𝟙 G) (trivialHom G G) R) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun a b => Quotient.sound ⟨a * b⁻¹, ?_⟩⟩
  change (NatTrans.app (𝟙 G) R).hom (a * b⁻¹) * b * (((trivialHom G G).app R).hom (a * b⁻¹))⁻¹ = a
  simp

/-- `H°_γ(K) ≤ H_γ(K)`: the generators of the identity component lie in the stabilizer.
Catches: H°_γ generated outside the stabilizer H_γ(K). Catalogue: nt-def-relevant-element. -/
theorem relStabilizerIdentityComponent_le {H : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    [(H ⋙ forget GrpCat).IsCorepresentable] (ιₗ ιᵣ : H ⟶ G) {K : Type u} [Field K]
    [Algebra F K] (γ : G.obj (CommAlgCat.of F K)) :
    relStabilizerIdentityComponent ιₗ ιᵣ γ ≤ relStabilizer ιₗ ιᵣ γ (𝟙 _) :=
  (Subgroup.closure_le _).2 fun _ h => h.1

section Corep

variable [(G ⋙ forget GrpCat).IsCorepresentable]

theorem coordHom_injective {S : CommAlgCat.{u} F} :
    Function.Injective (coordHom G : G.obj S → _) := fun _ _ h =>
  (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm.injective (CommAlgCat.hom_ext h)

/-- Points of `G(Ω)` are Zariski closed.
Catches the Zariski topology generated by {x(a) = 0}. Catalogue:
nt-def-relatively-semisimple-element. -/
theorem isClosed_singleton_zariski (Ω : Type u) [Field Ω] [Algebra F Ω]
    (x₀ : G.obj (CommAlgCat.of F Ω)) : IsClosed[zariskiTopology G Ω] {x₀} := by
  let _ := zariskiTopology G Ω
  rw [← isOpen_compl_iff]
  have : ({x₀}ᶜ : Set (G.obj (CommAlgCat.of F Ω))) = ⋃ a, {x | Algebra.TensorProduct.productMap
      (AlgHom.id F Ω) (coordHom G x) ((1 : Ω) ⊗ₜ a - coordHom G x₀ a ⊗ₜ 1) ≠ 0} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq, map_sub,
      Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_one, one_mul, mul_one,
      sub_ne_zero]
    refine ⟨fun hx => ?_, fun ⟨a, ha⟩ hx => ha (by rw [hx])⟩
    by_contra! h
    exact hx (coordHom_injective (AlgHom.ext h))
  rw [this]
  exact isOpen_iUnion fun a => TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, rfl⟩

/-- The Zariski topology on `G(Ω)` is `T₁`. -/
theorem t1Space_zariski (Ω : Type u) [Field Ω] [Algebra F Ω] :
    @T1Space (G.obj (CommAlgCat.of F Ω)) (zariskiTopology G Ω) :=
  @T1Space.mk _ (zariskiTopology G Ω) (isClosed_singleton_zariski Ω)

/-- Under the trivial action every element is relatively semisimple (orbits are points).
Catches a definition with an open orbit instead of a closed one. Catalogue: nt-def-relatively-semisimple-element. -/
theorem isRelSemisimple_trivial (H : CommAlgCat.{u} F ⥤ GrpCat.{u}) {R : CommAlgCat.{u} F}
    (γ : G.obj R) : IsRelSemisimple (trivialHom H G) (trivialHom H G) γ := by
  intro Ω _ _ _ f
  have : relOrbit (trivialHom H G) (trivialHom H G) γ f = {(G.map f).hom γ} := by
    ext x
    simp only [relOrbit, MulAction.mem_orbit_iff, twisted_smul, Set.mem_singleton_iff]
    change (∃ h : H.obj _, 1 * _ * 1⁻¹ = x) ↔ _
    simp [eq_comm]
  rw [this]
  exact isClosed_singleton_zariski Ω _

/-- Under the (transitive) translation action every element is relatively semisimple.
Catches: a closedness condition in the wrong ambient space. Catalogue:
nt-def-relatively-semisimple-element. -/
theorem isRelSemisimple_translation {R : CommAlgCat.{u} F} (γ : G.obj R) :
    IsRelSemisimple (𝟙 G) (trivialHom G G) γ := by
  intro Ω _ _ _ f
  rw [relOrbit_translation]
  exact @isClosed_univ _ (zariskiTopology G Ω)

/-- Under the translation action every element is relatively connected semisimple (`H_γ = 1`).
Catches connectedness asked of the orbit. Catalogue:
nt-def-relatively-connected-semisimple-element. -/
theorem isRelConnectedSemisimple_translation {R : CommAlgCat.{u} F} (γ : G.obj R) :
    IsRelConnectedSemisimple (𝟙 G) (trivialHom G G) γ := by
  refine ⟨isRelSemisimple_translation γ, fun Ω _ _ _ f => ?_⟩
  rw [relStabilizer_translation, Subgroup.coe_bot]
  exact @isConnected_singleton _ (zariskiTopology G Ω) _

/-- Under the translation action every element is relevant, for every character `χ`.
Catches a variant with χ trivial on all of H(K). Catalogue: nt-def-relevant-element. -/
theorem isRelevant_translation {K : Type u} [Field K] [Algebra F K]
    (χ : G.obj (CommAlgCat.of F K) →* ℂˣ) (γ : G.obj (CommAlgCat.of F K)) :
    IsRelevant (𝟙 G) (trivialHom G G) χ γ := by
  refine ⟨isRelSemisimple_translation γ, Subgroup.closure_le _ |>.2 fun h ⟨hs, _⟩ => ?_⟩
  rw [relStabilizer_translation, Subgroup.mem_bot] at hs
  simp [hs]

/-- If `χ = 1`, every relatively semisimple `γ` is relevant (Getz–Hahn, after Definition 12.18).
Catches: relevance that does not follow from semisimplicity for χ = 1. Catalogue:
nt-def-relevant-element. -/
theorem isRelevant_one {H : CommAlgCat.{u} F ⥤ GrpCat.{u}} [(H ⋙ forget GrpCat).IsCorepresentable]
    (ιₗ ιᵣ : H ⟶ G) {K : Type u} [Field K] [Algebra F K] (γ : G.obj (CommAlgCat.of F K))
    (hγ : IsRelSemisimple ιₗ ιᵣ γ) : IsRelevant ιₗ ιᵣ 1 γ :=
  ⟨hγ, fun _ _ => rfl⟩

/-- Under the (transitive) translation action every element is relatively regular.
Catches: the comparison of dimensions reversed (minimal orbit). Catalogue:
nt-def-relatively-regular-element. -/
theorem isRelRegular_translation {R : CommAlgCat.{u} F} (γ : G.obj R) :
    IsRelRegular (𝟙 G) (trivialHom G G) γ := by
  intro Ω _ _ _ f γ'
  rw [relOrbit_translation, relOrbit_translation]

/-- Under the translation pair `(𝟙, 1)`, `RO^χ_γ(f) = ∫_{H°_γ \ H} χ(h) f(h⁻¹ γ) dh/dt`: the
integrand is `f(ι_l(h)⁻¹ γ ι_r(h))`, not `f(ι_r(h)⁻¹ γ ι_l(h)) = f(γ h)`.
Catches a definition taking `relOrbitalIntegral` through `pairHom ι_r ι_l`.
Catalogue: nt-def-relative-orbital-integral. -/
theorem relOrbitalIntegral_translation {K : Type u} [Field K] [Algebra F K]
    [TopologicalSpace (G.obj (CommAlgCat.of F K))] [MeasurableSpace (G.obj (CommAlgCat.of F K))]
    [BorelSpace (G.obj (CommAlgCat.of F K))] (χ : G.obj (CommAlgCat.of F K) →* ℂˣ)
    (γ : G.obj (CommAlgCat.of F K))
    (μ : QuotientHaarData _ (relStabilizerIdentityComponent (𝟙 G) (trivialHom G G) γ))
    (f : G.obj (CommAlgCat.of F K) → ℂ) :
    relOrbitalIntegral (𝟙 G) (trivialHom G G) χ γ μ f =
      ∫ q, (χ q.out : ℂ) * f (q.out⁻¹ * γ) ∂μ.quot := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  change (χ q.out : ℂ) * f ((NatTrans.app (𝟙 G) _).hom q.out⁻¹ * γ *
    (((trivialHom G G).app _).hom q.out⁻¹)⁻¹) = (χ q.out : ℂ) * f (q.out⁻¹ * γ)
  simp

end Corep

section Comm

variable (hG : ∀ (S : CommAlgCat.{u} F) (a b : G.obj S), a * b = b * a)
include hG

/-- Group case, `G` commutative: every orbit is a point.
Catches an orbit of the left action taken through ι_l only. Catalogue: nt-con-orbit. -/
theorem relOrbit_groupCase_comm {R : CommAlgCat.{u} F} (γ : G.obj R) (S : CommAlgCat.{u} F)
    (f : R ⟶ S) : relOrbit (𝟙 G) (𝟙 G) γ f = {(G.map f).hom γ} := by
  ext x
  simp only [relOrbit, MulAction.mem_orbit_iff, twisted_smul, Set.mem_singleton_iff]
  change (∃ h : G.obj S, h * _ * h⁻¹ = x) ↔ _
  simp only [hG S _ ((G.map f).hom γ), mul_inv_cancel_right, exists_const]
  exact eq_comm

/-- Group case, `G` commutative: the stabilizer of every point is everything. -/
theorem relStabilizer_groupCase_comm {R : CommAlgCat.{u} F} (γ : G.obj R) (S : CommAlgCat.{u} F)
    (f : R ⟶ S) : relStabilizer (𝟙 G) (𝟙 G) γ f = ⊤ := by
  ext h
  simp only [relStabilizer, MulAction.mem_stabilizer_iff, twisted_smul, Subgroup.mem_top,
    iff_true]
  change h * _ * h⁻¹ = _
  rw [hG S h, mul_inv_cancel_right]

/-- Group case, `G` commutative: `G` is anisotropic modulo `Z_G`, so every element is elliptic
(the identity cocharacter of `𝔾_m` is not trivial, only central).
Catches a definition that requires cocharacters to be trivial rather than central. Catalogue:
nt-def-relatively-elliptic-element. -/
theorem isRelElliptic_groupCase_comm {R : CommAlgCat.{u} F} (γ : G.obj R) :
    IsRelElliptic (𝟙 G) (𝟙 G) γ := by
  rintro c - - S f _ ⟨u, rfl⟩
  have hz : c S f u ∈ center G S := ⟨trivial, fun _ _ _ _ => hG _ _ _⟩
  exact ⟨hz, c S f u, hz, rfl⟩

/-- Group case, `G` commutative: all orbits are points, so every element is relatively regular
(although no stabilizer is trivial).
Catches a definition that uses the trivial geometric stabilizer instead. Catalogue:
nt-def-relatively-regular-element. -/
theorem isRelRegular_groupCase_comm [(G ⋙ forget GrpCat).IsCorepresentable]
    {R : CommAlgCat.{u} F} (γ : G.obj R) : IsRelRegular (𝟙 G) (𝟙 G) γ := by
  intro Ω _ _ _ f γ'
  rw [relOrbit_groupCase_comm hG, relOrbit_groupCase_comm hG]
  let _ := zariskiTopology G Ω
  exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.homeomorphOfUnique _ _).isHomeomorph).le

/-- Group case, `G` commutative: distinct points are distinct relative classes.
Catches a quotient by the left action through ι_l. Catalogue: nt-def-relative-class. -/
theorem relClass_groupCase_comm_injective (R : CommAlgCat.{u} F) :
    letI := (pairHom (𝟙 G) (𝟙 G) R).twistedMulAction
    Function.Injective fun g =>
      (Quotient.mk (MulAction.orbitRel (G.obj R) (G.obj R)) g : RelClass (𝟙 G) (𝟙 G) R) := by
  intro a b hab
  obtain ⟨h, hh⟩ := Quotient.exact hab
  change (NatTrans.app (𝟙 G) R).hom h * b * ((NatTrans.app (𝟙 G) R).hom h)⁻¹ = a at hh
  simp only [NatTrans.id_app, GrpCat.hom_id, MonoidHom.id_apply] at hh
  rwa [hG R h b, mul_inv_cancel_right, eq_comm] at hh

/-- Group case, `G` commutative: `𝒪(G)^H = 𝒪(G)`, so `G(R) → (H \ G)(R)` is injective.
Catches a definition by invariance under ι_l(h) g ι_r(h). Catalogue: nt-def-geometric-relative-class. -/
theorem geomRelClass_groupCase_comm_injective [(G ⋙ forget GrpCat).IsCorepresentable]
    (R : CommAlgCat.{u} F) :
    Function.Injective fun g : G.obj R => (coordHom G g).comp (relInvariants (𝟙 G) (𝟙 G)).val := by
  intro a b hab
  have hinv : ∀ x, x ∈ relInvariants (𝟙 G) (𝟙 G) := fun x S h g => by
    change coordHom G (h * g * h⁻¹) x = _
    rw [hG S h g, mul_inv_cancel_right]
  exact coordHom_injective (AlgHom.ext fun x => congr_arg (· ⟨x, hinv x⟩) hab)

end Comm

/-- The map to geometric classes is constant on relative classes (`a(h · g) = a(g)` on `𝒪(G)^H`).
Catches: invariants for the wrong action (no H-invariance). Catalogue:
nt-def-geometric-relative-class. -/
theorem geomRelClass_const [(G ⋙ forget GrpCat).IsCorepresentable]
    {H : CommAlgCat.{u} F ⥤ GrpCat.{u}} (ιₗ ιᵣ : H ⟶ G) (R : CommAlgCat.{u} F) (h : H.obj R)
    (g : G.obj R) : (coordHom G ((ιₗ.app R).hom h * g * ((ιᵣ.app R).hom h)⁻¹)).comp
      (relInvariants ιₗ ιᵣ).val = (coordHom G g).comp (relInvariants ιₗ ιᵣ).val :=
  AlgHom.ext fun a => a.2 R h g

section Line

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- Naturality of coordinates: `(G(φ) x)^* = φ ∘ x^*`. -/
theorem coordHom_map {S T : CommAlgCat.{u} F} (φ : S ⟶ T) (x : G.obj S) :
    coordHom G ((G.map φ).hom x) = φ.hom.comp (coordHom G x) := by
  have h : (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm ((G.map φ).hom x) =
      (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x ≫ φ := by
    apply (G ⋙ forget GrpCat).corepresentableBy.homEquiv.injective
    rw [Equiv.apply_symm_apply, Functor.CorepresentableBy.homEquiv_comp, Equiv.apply_symm_apply]
    rfl
  simp only [coordHom, h]
  rfl

variable (Ω : Type u) [Field Ω] [Algebra F Ω]

/-- Evaluation `Ω[X] → Ω` at `s`, as a morphism of `F`-algebras. -/
def evAt (s : Ω) : CommAlgCat.of F (Polynomial Ω) ⟶ CommAlgCat.of F Ω :=
  CommAlgCat.ofHom ((Polynomial.aeval s).restrictScalars F)

variable {Ω}

/-- The point `ℓ(s) ∈ G(Ω)` of a line `ℓ ∈ G(Ω[X])`. -/
abbrev linePt (ℓ : G.obj (CommAlgCat.of F (Polynomial Ω))) (s : Ω) :
    G.obj (CommAlgCat.of F Ω) :=
  (G.map (evAt Ω s)).hom ℓ

/-- Along a line `ℓ ∈ G(Ω[X])`, every coordinate `a ∈ Ω ⊗_F 𝒪(G)` is a polynomial in `s`. -/
theorem productMap_linePt (ℓ : G.obj (CommAlgCat.of F (Polynomial Ω)))
    (a : Ω ⊗[F] (G ⋙ forget GrpCat).coreprX) (s : Ω) :
    Algebra.TensorProduct.productMap (AlgHom.id F Ω) (coordHom G (linePt ℓ s)) a =
      (Algebra.TensorProduct.productMap ((Algebra.ofId Ω (Polynomial Ω)).restrictScalars F)
        (coordHom G ℓ) a).eval s := by
  rw [coordHom_map]
  suffices h : Algebra.TensorProduct.productMap (AlgHom.id F Ω) ((evAt Ω s).hom.comp
      (coordHom G ℓ)) = ((Polynomial.aeval s).restrictScalars F).comp
      (Algebra.TensorProduct.productMap ((Algebra.ofId Ω (Polynomial Ω)).restrictScalars F)
        (coordHom G ℓ)) from DFunLike.congr_fun h a
  refine Algebra.TensorProduct.ext' fun x y => ?_
  simp [evAt]

/-- A Zariski open set containing one point of a line contains all but finitely many. -/
theorem finite_linePt_notMem (ℓ : G.obj (CommAlgCat.of F (Polynomial Ω)))
    {U : Set (G.obj (CommAlgCat.of F Ω))} (hU : IsOpen[zariskiTopology G Ω] U) (s₀ : Ω)
    (hs₀ : linePt ℓ s₀ ∈ U) : {s | linePt ℓ s ∉ U}.Finite := by
  induction hU generalizing s₀ with
  | basic V hV =>
    obtain ⟨a, rfl⟩ := hV
    simp only [Set.mem_ofPred_eq, not_not, productMap_linePt] at hs₀ ⊢
    exact Polynomial.finite_setOfPred_isRoot fun h => hs₀ (by rw [h, Polynomial.eval_zero])
  | univ => simp
  | inter V W _ _ ihV ihW =>
    refine ((ihV s₀ hs₀.1).union (ihW s₀ hs₀.2)).subset fun s hs => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hs ⟨h.1, h.2⟩
  | sUnion S _ ih =>
    obtain ⟨V, hV, hsV⟩ := hs₀
    exact (ih V hV s₀ hsV).subset fun s hs hsV' => hs ⟨V, hV, hsV'⟩

/-- A Zariski closed set containing infinitely many points of a line contains all of them. -/
theorem linePt_mem_of_isClosed (ℓ : G.obj (CommAlgCat.of F (Polynomial Ω)))
    {C : Set (G.obj (CommAlgCat.of F Ω))} (hC : IsClosed[zariskiTopology G Ω] C) {T : Set Ω}
    (hT : T.Infinite) (hTC : ∀ s ∈ T, linePt ℓ s ∈ C) (s₀ : Ω) : linePt ℓ s₀ ∈ C := by
  by_contra h
  have := finite_linePt_notMem ℓ (@IsClosed.isOpen_compl _ (zariskiTopology G Ω) _ hC) s₀ h
  exact hT (this.subset fun s hs => by simpa using hTC s hs)

/-- The points of a line over an infinite set form a Zariski irreducible set. -/
theorem isIrreducible_linePt (ℓ : G.obj (CommAlgCat.of F (Polynomial Ω))) {T : Set Ω}
    (hT : T.Infinite) : @IsIrreducible _ (zariskiTopology G Ω) (linePt ℓ '' T) := by
  refine ⟨hT.nonempty.image _, ?_⟩
  rintro u v hu hv ⟨_, ⟨s, -, rfl⟩, hsu⟩ ⟨_, ⟨t, -, rfl⟩, htv⟩
  obtain ⟨r, hrT, hr⟩ := (hT.sdiff ((finite_linePt_notMem ℓ hu s hsu).union
    (finite_linePt_notMem ℓ hv t htv))).nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hr
  exact ⟨linePt ℓ r, ⟨r, hrT, rfl⟩, hr.1, hr.2⟩

/-- A set containing two distinct points of a line over an infinite `T ⊆ Ω` has topological
Krull dimension at least one. -/
theorem one_le_topologicalKrullDim_of_linePt (ℓ : G.obj (CommAlgCat.of F (Polynomial Ω)))
    {O : Set (G.obj (CommAlgCat.of F Ω))} {T : Set Ω} (hT : T.Infinite)
    (hTO : ∀ s ∈ T, linePt ℓ s ∈ O) {s t : Ω} (hs : s ∈ T) (ht : t ∈ T)
    (hst : linePt ℓ s ≠ linePt ℓ t) :
    letI := zariskiTopology G Ω; 1 ≤ topologicalKrullDim O := by
  let _ := zariskiTopology G Ω
  have := t1Space_zariski (G := G) Ω
  have hWO : linePt ℓ '' T ⊆ O := by rintro _ ⟨r, hr, rfl⟩; exact hTO r hr
  have := Subtype.irreducibleSpace (isIrreducible_linePt ℓ hT)
  have hY : IsIrreducible (Set.range (Set.inclusion hWO)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _
      (continuous_inclusion hWO).continuousOn
  let p : O := ⟨linePt ℓ s, hTO s hs⟩
  let q : O := ⟨linePt ℓ t, hTO t ht⟩
  have hp : p ∈ Set.range (Set.inclusion hWO) := ⟨⟨_, s, hs, rfl⟩, rfl⟩
  have hq : q ∈ Set.range (Set.inclusion hWO) := ⟨⟨_, t, ht, rfl⟩, rfl⟩
  refine Order.one_le_krullDim_iff.2 ⟨{p}, ⟨closure _, hY.closure, isClosed_closure⟩, ?_⟩
  refine SetLike.lt_iff_le_and_exists.2 ⟨fun x hx => ?_, q, subset_closure hq, fun h => ?_⟩
  · rw [TopologicalSpace.IrreducibleCloseds.mem_singleton.1 hx]
    exact subset_closure hp
  · exact hst (congrArg Subtype.val (TopologicalSpace.IrreducibleCloseds.mem_singleton.1 h)).symm

end Line

/-- Under the (transitive) translation action `(𝟙, 1)` only the constants are invariant:
`𝒪(G)^H = F`, so there is a single geometric class. Invariance at the universal point
`u ∈ G(𝒪(G))` (with `u^* = id`) and `g = 1` gives `a = 1^*(a) ∈ F`.
Catches: invariants under the points `H(F)` only, or no invariance condition (`𝒪(G)^H = 𝒪(G)`).
Catalogue: nt-def-geometric-relative-class. -/
theorem relInvariants_translation_eq_bot [(G ⋙ forget GrpCat).IsCorepresentable] :
    relInvariants (𝟙 G) (trivialHom G G) = ⊥ := by
  refine eq_bot_iff.2 fun a ha => ?_
  let X := (G ⋙ forget GrpCat).coreprX
  let u : G.obj X := (G ⋙ forget GrpCat).corepresentableBy.homEquiv (𝟙 X)
  have hu : coordHom G u = AlgHom.id F X := by simp [u, coordHom]; rfl
  have h := ha X u 1
  let φ : CommAlgCat.of F F ⟶ X := CommAlgCat.ofHom (Algebra.ofId F X)
  have h1 : (1 : G.obj X) = (G.map φ).hom 1 := (map_one _).symm
  simp only [NatTrans.id_app, GrpCat.hom_id, MonoidHom.id_apply, trivialHom_apply, inv_one,
    mul_one, hu] at h
  change a = _ at h
  rw [h, h1, coordHom_map]
  exact Algebra.mem_bot.2 ⟨_, rfl⟩

/-- A space with at most one point has topological Krull dimension at most zero. -/
theorem topologicalKrullDim_nonpos {X : Type*} [TopologicalSpace X] [Subsingleton X] :
    topologicalKrullDim X ≤ 0 := by
  have : Subsingleton (TopologicalSpace.IrreducibleCloseds X) := ⟨fun a b =>
    TopologicalSpace.IrreducibleCloseds.ext
      (a.isIrreducible.nonempty.eq_univ.trans b.isIrreducible.nonempty.eq_univ.symm)⟩
  exact Order.krullDim_nonpos_of_subsingleton

/-- The polynomial `x² - 1` over `ℚ`. -/
abbrev mu2Poly : Polynomial ℚ := Polynomial.X ^ 2 - 1

/-- `μ₂ = Spec ℚ[x]/(x² - 1)`: `A ↦ {x ∈ Aˣ | x² = 1}`, a finite disconnected group functor. -/
def mu2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (rootsOfUnity 2 A)
  map f := GrpCat.ofHom (restrictRootsOfUnity f.hom 2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `x² = 1` in `ℚ[x]/(x² - 1)`. -/
theorem root_sq_mu2Poly : AdjoinRoot.root mu2Poly ^ 2 = 1 := by
  have h := AdjoinRoot.eval₂_root mu2Poly
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
  exact sub_eq_zero.1 h

/-- `μ₂` is corepresented by `ℚ[x]/(x² - 1)`: a point is the image of `x`. -/
def mu2Corep :
    (mu2 ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ (AdjoinRoot mu2Poly)) where
  homEquiv {Y} :=
    { toFun := fun f => (rootsOfUnity.mkOfPowEq (f.hom (AdjoinRoot.root mu2Poly))
        (by rw [← map_pow, root_sq_mu2Poly, map_one]) : rootsOfUnity 2 Y)
      invFun := fun u => CommAlgCat.ofHom (AdjoinRoot.liftAlgHom mu2Poly (Algebra.ofId ℚ Y)
        (((show rootsOfUnity 2 Y from u) : Yˣ) : Y) (by
          have h : ((show rootsOfUnity 2 Y from u) : Yˣ) ^ 2 = 1 :=
            (mem_rootsOfUnity _ _).1 (show rootsOfUnity 2 Y from u).2
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
          rw [← Units.val_pow_eq_pow_val, h, Units.val_one, sub_self]))
      left_inv := fun f => CommAlgCat.hom_ext (AdjoinRoot.algHom_ext (by simp))
      right_inv := fun u => Subtype.ext (Units.ext (by simp)) }
  homEquiv_comp _ _ := Subtype.ext (Units.ext rfl)

instance : (mu2 ⋙ forget GrpCat).IsCorepresentable := mu2Corep.isCorepresentable

/-- `μ₂` is commutative. -/
theorem mu2_comm (S : CommAlgCat.{0} ℚ) (a b : mu2.obj S) : a * b = b * a :=
  mul_comm (show rootsOfUnity 2 S from a) b

/-- `-1 ∈ μ₂(A)`. -/
def mu2NegOne (A : CommAlgCat.{0} ℚ) : mu2.obj A :=
  (rootsOfUnity.mkOfPowEq (-1 : A) (by norm_num) : rootsOfUnity 2 A)

/-- `-1 ≠ 1` in `μ₂(Ω)` (characteristic `0`). -/
theorem mu2NegOne_ne_one (Ω : Type) [Field Ω] [Algebra ℚ Ω] :
    mu2NegOne (CommAlgCat.of ℚ Ω) ≠ 1 := fun h => by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  have h' := congrArg (fun x : rootsOfUnity 2 Ω => ((x : Ωˣ) : Ω)) h
  simp only [mu2NegOne, rootsOfUnity.coe_mkOfPowEq] at h'
  change (-1 : Ω) = 1 at h'
  norm_num at h'

instance (Ω : Type) [Field Ω] [Algebra ℚ Ω] : Finite (mu2.obj (CommAlgCat.of ℚ Ω)) :=
  inferInstanceAs (Finite (rootsOfUnity 2 Ω))

/-- `μ₂(Ω)` with its Zariski topology is discrete (finite and `T₁`). -/
theorem discreteTopology_mu2 (Ω : Type) [Field Ω] [Algebra ℚ Ω] :
    @DiscreteTopology (mu2.obj (CommAlgCat.of ℚ Ω)) (zariskiTopology mu2 Ω) :=
  @Finite.instDiscreteTopology _ (zariskiTopology mu2 Ω) (t1Space_zariski Ω) _

/-- Group case on `μ₂` over `ℚ`: `γ = 1` is relatively semisimple (its orbit is a point) but
not relatively connected semisimple (its stabilizer `μ₂ = {±1}` is disconnected).
Catches: dropping the connectedness of H_γ (μ₂ would pass). Catalogue:
nt-def-relatively-connected-semisimple-element. -/
theorem isRelSemisimple_and_not_isRelConnectedSemisimple_mu2 :
    IsRelSemisimple (𝟙 mu2) (𝟙 mu2) (1 : mu2.obj (CommAlgCat.of ℚ ℚ)) ∧
      ¬ IsRelConnectedSemisimple (𝟙 mu2) (𝟙 mu2) (1 : mu2.obj (CommAlgCat.of ℚ ℚ)) := by
  have hss : IsRelSemisimple (𝟙 mu2) (𝟙 mu2) (1 : mu2.obj (CommAlgCat.of ℚ ℚ)) := by
    intro Ω _ _ _ f
    rw [relOrbit_groupCase_comm mu2_comm]
    exact isClosed_singleton_zariski Ω _
  refine ⟨hss, fun ⟨_, h⟩ => ?_⟩
  have hc := h (AlgebraicClosure ℚ) (CommAlgCat.ofHom (Algebra.ofId ℚ _))
  rw [relStabilizer_groupCase_comm mu2_comm, Subgroup.coe_top] at hc
  let _ := zariskiTopology mu2 (AlgebraicClosure ℚ)
  have := discreteTopology_mu2 (AlgebraicClosure ℚ)
  exact mu2NegOne_ne_one (AlgebraicClosure ℚ)
    (hc.isPreconnected.subsingleton (Set.mem_univ _) (Set.mem_univ _))

/-- The value `x ∈ A` of a point `x ∈ μ₂(A)`. -/
def mu2Val {A : CommAlgCat.{0} ℚ} (x : mu2.obj A) : A := ((show rootsOfUnity 2 A from x) : Aˣ)

theorem mu2_ext {A : CommAlgCat.{0} ℚ} {x y : mu2.obj A} (h : mu2Val x = mu2Val y) : x = y :=
  Subtype.ext (Units.ext h)

/-- In the (discrete) Zariski topology on `μ₂(Ω)`, the component of `1` in any `s ∋ 1` is `{1}`. -/
theorem eq_one_of_mem_connectedComponentIn_mu2 {Ω : Type} [Field Ω] {_ : Algebra ℚ Ω}
    {s : Set (mu2.obj (CommAlgCat.of ℚ Ω))} {x : mu2.obj (CommAlgCat.of ℚ Ω)} (h1 : 1 ∈ s)
    (hx : x ∈ @connectedComponentIn _ (zariskiTopology mu2 Ω) s 1) : x = 1 := by
  let _ := zariskiTopology mu2 Ω
  have := discreteTopology_mu2 Ω
  exact isPreconnected_connectedComponentIn.subsingleton hx (mem_connectedComponentIn h1)

/-- On `μ₂` over `ℚ` (group case, `γ = 1`): `H°_γ(ℚ)` is trivial while `H_γ(ℚ) = μ₂(ℚ)` is not.
Catches a definition with H°_γ = H_γ, without the identity component. Catalogue: nt-def-relevant-element. -/
theorem relStabilizerIdentityComponent_mu2 :
    relStabilizerIdentityComponent (𝟙 mu2) (𝟙 mu2) (1 : mu2.obj (CommAlgCat.of ℚ ℚ)) = ⊥ ∧
      relStabilizer (𝟙 mu2) (𝟙 mu2) (1 : mu2.obj (CommAlgCat.of ℚ ℚ)) (𝟙 _) ≠ ⊥ := by
  refine ⟨eq_bot_iff.2 ((Subgroup.closure_le _).2 fun h ⟨_, hh⟩ => ?_), fun hb => ?_⟩
  · have h1 := congrArg mu2Val (eq_one_of_mem_connectedComponentIn_mu2 (Subgroup.one_mem _) hh)
    exact Subgroup.mem_bot.2 (mu2_ext (RingHom.injective
      (IsScalarTower.toAlgHom ℚ ℚ (AlgebraicClosure ℚ)).toRingHom (h1.trans (map_one _).symm)))
  · rw [relStabilizer_groupCase_comm mu2_comm] at hb
    exact mu2NegOne_ne_one ℚ (Subgroup.mem_bot.1 (hb ▸ Subgroup.mem_top (mu2NegOne _)))

/-- The sign character `μ₂(ℚ) = {±1} → ℂˣ`. -/
def mu2Sign : mu2.obj (CommAlgCat.of ℚ ℚ) →* ℂˣ :=
  (Units.map (Rat.castHom ℂ : ℚ →* ℂ)).comp (rootsOfUnity 2 ℚ).subtype

/-- Group case on `μ₂` over `ℚ`: `γ = 1` is relevant for the nontrivial sign character, although
the sign is nontrivial on the stabilizer `H_γ(ℚ)` (it is trivial on `H°_γ(ℚ) = 1`).
Catches: a definition with χ trivial on H_γ(K) instead of H°_γ(K). Catalogue: nt-def-relevant-element. -/
theorem isRelevant_mu2_sign :
    mu2Sign (mu2NegOne _) = -1 ∧
      IsRelevant (𝟙 mu2) (𝟙 mu2) mu2Sign (1 : mu2.obj (CommAlgCat.of ℚ ℚ)) ∧
      ¬ relStabilizer (𝟙 mu2) (𝟙 mu2) (1 : mu2.obj (CommAlgCat.of ℚ ℚ)) (𝟙 _) ≤ mu2Sign.ker := by
  have hs : mu2Sign (mu2NegOne _) = -1 := Units.ext (show (Rat.castHom ℂ) (-1 : ℚ) = -1 by simp)
  refine ⟨hs, ⟨isRelSemisimple_and_not_isRelConnectedSemisimple_mu2.1, ?_⟩, fun hle => ?_⟩
  · rw [relStabilizerIdentityComponent_mu2.1]
    exact bot_le
  · rw [relStabilizer_groupCase_comm mu2_comm] at hle
    have := hle (Subgroup.mem_top (mu2NegOne _))
    rw [MonoidHom.mem_ker, hs] at this
    have := congrArg (fun x : ℂˣ => (x : ℂ)) this
    norm_num at this

section SL2

open NT.Witnesses.AlgebraicGeometry.Group.Reductive.QuasiSplit

local notation "SL₂ℚ" => NT.Witnesses.AlgebraicGeometry.Group.Reductive.QuasiSplit.sl2 ℚ

/-- The cocharacter `t ↦ diag(t, t⁻¹)` of `SL₂`. -/
def diagCochar (S : CommAlgCat.{0} ℚ) : Sˣ →* Matrix.SpecialLinearGroup (Fin 2) S where
  toFun t := ⟨Matrix.diagonal ![(t : S), ((t⁻¹ : Sˣ) : S)], by
    simp [Matrix.det_diagonal, Fin.prod_univ_two]⟩
  map_one' := Subtype.ext (by
    simp only [inv_one, Units.val_one, Matrix.SpecialLinearGroup.coe_one]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> rfl)
  map_mul' s t := Subtype.ext (by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [mul_comm])

/-- `diagCochar S t = diag(t, t⁻¹)`. -/
theorem diagCochar_apply (S : CommAlgCat.{0} ℚ) (t : Sˣ) :
    (diagCochar S t : Matrix (Fin 2) (Fin 2) S) = Matrix.diagonal ![(t : S), ((t⁻¹ : Sˣ) : S)] :=
  rfl

/-- Group case on `SL₂` over `ℚ`: `γ = 1` is not relatively elliptic, since the split torus
`t ↦ diag(t, t⁻¹)` lies in `H_γ = SL₂` but not in the centre (`diag(2, 1/2)` does not commute
with `[[1, 1], [0, 1]]`).
Catches: anisotropy modulo all of H_γ (a vacuous condition). Catalogue:
nt-def-relatively-elliptic-element. -/
theorem not_isRelElliptic_sl2_one :
    ¬ IsRelElliptic (𝟙 (SL₂ℚ)) (𝟙 (SL₂ℚ)) (1 : (SL₂ℚ).obj (CommAlgCat.of ℚ ℚ)) := by
  intro h
  have hc := h (fun S _ => diagCochar S) (fun S f => ?_) (fun S S' f g t => ?_)
    (CommAlgCat.of ℚ ℚ) (𝟙 _) ⟨Units.mk0 (2 : ℚ) two_ne_zero, rfl⟩
  · obtain ⟨⟨-, hz⟩, -⟩ := hc
    let U : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    have hcomm : diagCochar (CommAlgCat.of ℚ ℚ) (Units.mk0 2 two_ne_zero) * U =
        U * diagCochar (CommAlgCat.of ℚ ℚ) (Units.mk0 2 two_ne_zero) :=
      (hz (CommAlgCat.of ℚ ℚ) (𝟙 _) U trivial).eq
    have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℚ =>
      (M : Matrix (Fin 2) (Fin 2) ℚ) 0 1) hcomm
    change ((diagCochar (CommAlgCat.of ℚ ℚ) (Units.mk0 2 two_ne_zero) :
        Matrix (Fin 2) (Fin 2) ℚ) * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 =
      (!![1, 1; 0, 1] * (diagCochar (CommAlgCat.of ℚ ℚ) (Units.mk0 2 two_ne_zero) :
        Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 1 at h01
    rw [diagCochar_apply] at h01
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · rintro _ ⟨t, rfl⟩
    simp only [relStabilizer, MulAction.mem_stabilizer_iff, twisted_smul]
    simp [pairHom]
  · refine Subtype.ext (Matrix.ext fun i j => ?_)
    change g.hom ((diagCochar S t : Matrix (Fin 2) (Fin 2) S) i j) =
      (diagCochar S' (Units.map g.hom.toRingHom.toMonoidHom t) : Matrix (Fin 2) (Fin 2) S') i j
    rw [diagCochar_apply, diagCochar_apply]
    fin_cases i <;> fin_cases j <;> simp

end SL2

/-- The additive group `𝔾_a`: `A ↦ A` (written multiplicatively). -/
def ga : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (Multiplicative A)
  map f := GrpCat.ofHom (AddMonoidHom.toMultiplicative (f.hom : _ →+ _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾_a` is corepresented by `ℚ[x]`: a point is the image of `x`. -/
def gaCorep : (ga ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ (Polynomial ℚ)) where
  homEquiv {Y} :=
    { toFun := fun f => Multiplicative.ofAdd (f.hom Polynomial.X)
      invFun := fun x => CommAlgCat.ofHom (Polynomial.aeval (Multiplicative.toAdd x))
      left_inv := fun f => CommAlgCat.hom_ext (Polynomial.algHom_ext (by simp; rfl))
      right_inv := fun x => by simp; rfl }
  homEquiv_comp _ _ := rfl

instance : (ga ⋙ forget GrpCat).IsCorepresentable := gaCorep.isCorepresentable

theorem ga_comm (S : CommAlgCat.{0} ℚ) (a b : ga.obj S) : a * b = b * a :=
  mul_comm (show Multiplicative S from a) b

/-- The line `x ∈ 𝔾_a(Ω[x])` passes through every point of `𝔾_a(Ω)`. -/
theorem linePt_ga {Ω : Type} [Field Ω] [Algebra ℚ Ω] (s : Ω) :
    linePt (G := ga) (Multiplicative.ofAdd Polynomial.X) s = Multiplicative.ofAdd s := by
  change Multiplicative.ofAdd (Polynomial.aeval s Polynomial.X) = _
  rw [Polynomial.aeval_X]

/-- `𝔾_a(Ω)` is Zariski irreducible, for `Ω` algebraically closed. -/
theorem isIrreducible_univ_ga (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℚ Ω] :
    @IsIrreducible (ga.obj (CommAlgCat.of ℚ Ω)) (zariskiTopology ga Ω) Set.univ := by
  have h := isIrreducible_linePt (G := ga) (Multiplicative.ofAdd Polynomial.X)
    (Set.infinite_univ (α := Ω))
  have e : linePt (G := ga) (Multiplicative.ofAdd Polynomial.X) '' Set.univ = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨Multiplicative.toAdd x, trivial, linePt_ga (Ω := Ω) _⟩
  rwa [e] at h

/-- The character `x ↦ eˣ` of `𝔾_a(ℚ) = ℚ`. -/
def gaExp : ga.obj (CommAlgCat.of ℚ ℚ) →* ℂˣ where
  toFun x := Units.mk0 (Complex.exp ((Multiplicative.toAdd (show Multiplicative ℚ from x) : ℚ) : ℂ))
    (Complex.exp_ne_zero _)
  map_one' := Units.ext (by change Complex.exp (((0 : ℚ) : ℚ) : ℂ) = 1; simp)
  map_mul' x y := Units.ext (by
    simp only [Units.val_mk0, Units.val_mul, ← Complex.exp_add, ← Rat.cast_add]
    rfl)

/-- Group case on `𝔾_a` over `ℚ`, `γ = 1`: `H_γ = 𝔾_a` is connected, so `H°_γ(ℚ) = ℚ ≠ 1`, and
`γ` is relatively semisimple but not relevant for `x ↦ eˣ` (`e ≠ 1`).
Catches: H°_γ = 1 always (relevance vacuous); a dropped semisimplicity clause. Catalogue:
nt-def-relevant-element. -/
theorem relStabilizerIdentityComponent_ga_ne_bot_and_not_isRelevant :
    relStabilizerIdentityComponent (𝟙 ga) (𝟙 ga) (1 : ga.obj (CommAlgCat.of ℚ ℚ)) ≠ ⊥ ∧
      IsRelSemisimple (𝟙 ga) (𝟙 ga) (1 : ga.obj (CommAlgCat.of ℚ ℚ)) ∧
      ¬ IsRelevant (𝟙 ga) (𝟙 ga) gaExp (1 : ga.obj (CommAlgCat.of ℚ ℚ)) := by
  let x : ga.obj (CommAlgCat.of ℚ ℚ) := Multiplicative.ofAdd (1 : ℚ)
  have hx : x ∈ relStabilizerIdentityComponent (𝟙 ga) (𝟙 ga) (1 : ga.obj (CommAlgCat.of ℚ ℚ)) := by
    refine Subgroup.subset_closure ⟨by rw [relStabilizer_groupCase_comm ga_comm]; trivial, ?_⟩
    rw [relStabilizer_groupCase_comm ga_comm, Subgroup.coe_top]
    let _ := zariskiTopology ga (AlgebraicClosure ℚ)
    exact (isIrreducible_univ_ga (AlgebraicClosure ℚ)).2.isPreconnected.subset_connectedComponentIn
      (Set.mem_univ _) subset_rfl (Set.mem_univ _)
  have hx1 : x ≠ 1 := fun h => one_ne_zero (congrArg Multiplicative.toAdd h)
  refine ⟨fun hb => hx1 (Subgroup.mem_bot.1 (hb ▸ hx)), fun Ω _ _ _ f => ?_, fun ⟨_, h⟩ => ?_⟩
  · rw [relOrbit_groupCase_comm ga_comm]
    exact isClosed_singleton_zariski Ω _
  · have h1 := congrArg (fun u : ℂˣ => (u : ℂ)) (h hx)
    change Complex.exp (((1 : ℚ) : ℝ) : ℂ) = 1 at h1
    rw [← Complex.ofReal_exp, Complex.ofReal_eq_one, Real.exp_eq_one_iff] at h1
    norm_num at h1

/-- Relevance in `G(A)` asks relevance at EVERY place: with two places, `χ_0 = 1` and
`χ_1 = eˣ` on `𝔾_a(ℚ)`, `γ = 1` is relevant at the first and not at the second, hence not relevant.
Catches a definition that asks relevance at some place only.
Catalogue: nt-def-relevant-element. -/
theorem not_isRelevantAtPlaces_ga :
    IsRelevant (𝟙 ga) (𝟙 ga) (1 : ga.obj (CommAlgCat.of ℚ ℚ) →* ℂˣ) 1 ∧
      ¬ IsRelevantAtPlaces (𝟙 ga) (𝟙 ga) (V := Fin 2) (A := CommAlgCat.of ℚ ℚ) (fun _ => ℚ)
        (fun _ => 𝟙 _) ![1, gaExp] 1 := by
  refine ⟨isRelevant_one _ _ _ relStabilizerIdentityComponent_ga_ne_bot_and_not_isRelevant.2.1,
    fun h => relStabilizerIdentityComponent_ga_ne_bot_and_not_isRelevant.2.2 ?_⟩
  simpa using h 1

/-- A point `(a, b)` of the `ax + b` group over `A`: `a ∈ Aˣ`, `b ∈ A`. -/
@[ext] structure AxB (A : Type) [CommRing A] where
  /-- The linear part. -/
  a : Aˣ
  /-- The translation part. -/
  b : A

namespace AxB

variable {A : Type} [CommRing A]

instance : Mul (AxB A) := ⟨fun x y => ⟨x.a * y.a, x.b + x.a * y.b⟩⟩
instance : One (AxB A) := ⟨⟨1, 0⟩⟩
instance : Inv (AxB A) := ⟨fun x => ⟨x.a⁻¹, -(↑x.a⁻¹ * x.b)⟩⟩

@[simp] theorem mul_a (x y : AxB A) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : AxB A) : (x * y).b = x.b + x.a * y.b := rfl
@[simp] theorem one_a : (1 : AxB A).a = 1 := rfl
@[simp] theorem one_b : (1 : AxB A).b = 0 := rfl
@[simp] theorem inv_a (x : AxB A) : x⁻¹.a = x.a⁻¹ := rfl
@[simp] theorem inv_b (x : AxB A) : x⁻¹.b = -(↑x.a⁻¹ * x.b) := rfl

instance : Group (AxB A) :=
  Group.ofLeftAxioms (fun x y z => AxB.ext (mul_assoc _ _ _) (by simp; ring))
    (fun x => AxB.ext (one_mul _) (by simp)) (fun x => AxB.ext (inv_mul_cancel _) (by simp))

/-- `AxB` on ring homomorphisms. -/
def map {B : Type} [CommRing B] (φ : A →+* B) : AxB A →* AxB B where
  toFun x := ⟨Units.map φ x.a, φ x.b⟩
  map_one' := AxB.ext (map_one _) (map_zero _)
  map_mul' x y := AxB.ext (map_mul (Units.map (φ : A →* B)) _ _) (by
    simp only [mul_b, map_add, map_mul, Units.coe_map, MonoidHom.coe_coe])

end AxB

/-- The `ax + b` group `A ↦ Aˣ ⋉ A` over `ℚ`. -/
def axb : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (AxB A)
  map f := GrpCat.ofHom (AxB.map (f.hom : _ →+* _))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

open NT.Witnesses.AlgebraicGeometry.Group.Reductive.QuasiSplit in
/-- The `ax + b` group is corepresented by `ℚ[t, t⁻¹] ⊗ ℚ[x]`. -/
def axbCorep : (axb ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of ℚ (LaurentPolynomial ℚ ⊗[ℚ] Polynomial ℚ)) where
  homEquiv {Y} :=
    { toFun := fun f => (⟨(gmCorep ℚ).homEquiv
          (CommAlgCat.ofHom (f.hom.comp Algebra.TensorProduct.includeLeft)),
        f.hom (1 ⊗ₜ Polynomial.X)⟩ : AxB Y)
      invFun := fun x => CommAlgCat.ofHom (Algebra.TensorProduct.productMap
        ((gmCorep ℚ).homEquiv.symm (show AxB Y from x).a).hom
        (Polynomial.aeval (show AxB Y from x).b))
      left_inv := fun f => CommAlgCat.hom_ext (Algebra.TensorProduct.ext
        (by rw [CommAlgCat.hom_ofHom, Algebra.TensorProduct.productMap_left,
          Equiv.symm_apply_apply, CommAlgCat.hom_ofHom])
        (Polynomial.algHom_ext (by simp [← Algebra.TensorProduct.one_def])))
      right_inv := fun x => AxB.ext ((congrArg (gmCorep ℚ).homEquiv (CommAlgCat.hom_ext
          (Algebra.TensorProduct.productMap_left _ _))).trans
          ((gmCorep ℚ).homEquiv.apply_symm_apply _)) (by simp) }
  homEquiv_comp _ _ := AxB.ext (Units.ext rfl) rfl

instance : (axb ⋙ forget GrpCat).IsCorepresentable := axbCorep.isCorepresentable

/-- The point `(1, 1)` of the `ax + b` group. -/
def axbOneOne (A : CommAlgCat.{0} ℚ) : axb.obj A := (⟨1, 1⟩ : AxB A)

/-- The line `s ↦ (1, s)` in the `ax + b` group. -/
theorem linePt_axb {Ω : Type} [Field Ω] [Algebra ℚ Ω] (s : Ω) :
    linePt (G := axb) (⟨1, Polynomial.X⟩ : AxB (Polynomial Ω)) s = (⟨1, s⟩ : AxB Ω) := by
  change (⟨Units.map _ 1, Polynomial.aeval s Polynomial.X⟩ : AxB Ω) = _
  rw [map_one, Polynomial.aeval_X]

/-- Group case on the `ax + b` group: `(1, s)`, `s ≠ 0`, is conjugate to `(1, 1)`
(by `(s, 0)`), so the orbit of `(1, 1)` contains the punctured line. -/
theorem linePt_mem_relOrbit_axb {Ω : Type} [Field Ω] [Algebra ℚ Ω] {R : CommAlgCat.{0} ℚ}
    (f : R ⟶ CommAlgCat.of ℚ Ω) (s : Ω) (hs : s ≠ 0) :
    linePt (G := axb) (⟨1, Polynomial.X⟩ : AxB (Polynomial Ω)) s ∈
      relOrbit (𝟙 axb) (𝟙 axb) (axbOneOne R) f := by
  rw [relOrbit_groupCase_map, linePt_axb]
  refine isConj_iff.2 ⟨(⟨Units.mk0 s hs, 0⟩ : AxB Ω), AxB.ext (by
    change (Units.mk0 s hs * Units.map _ 1 * (Units.mk0 s hs)⁻¹ : Ωˣ) = 1
    simp) ?_⟩
  show ((⟨Units.mk0 s hs, 0⟩ : AxB Ω) * AxB.map (f.hom : R →+* Ω) ⟨1, 1⟩ *
    (⟨Units.mk0 s hs, 0⟩ : AxB Ω)⁻¹).b = s
  simp [AxB.map]

/-- Group case on the `ax + b` group over `ℚ`: `(1, 1)` is not relatively semisimple; its orbit
`{(1, s) | s ≠ 0}` is not Zariski closed (its closure contains `1 = (1, 0)`).
Catches: a vacuous or locally-closed condition (every orbit qualifies). Catalogue:
nt-def-relatively-semisimple-element. -/
theorem not_isRelSemisimple_axb :
    ¬ IsRelSemisimple (𝟙 axb) (𝟙 axb) (axbOneOne (CommAlgCat.of ℚ ℚ)) := by
  intro h
  let Ω := AlgebraicClosure ℚ
  let f : CommAlgCat.of ℚ ℚ ⟶ CommAlgCat.of ℚ Ω := CommAlgCat.ofHom (Algebra.ofId ℚ Ω)
  have h0 := linePt_mem_of_isClosed _ (h Ω f) (Set.finite_singleton (0 : Ω)).infinite_compl
    (fun s hs => linePt_mem_relOrbit_axb f s hs) 0
  have hl : linePt (G := axb) (⟨1, Polynomial.X⟩ : AxB (Polynomial Ω)) 0 = 1 := linePt_axb 0
  rw [relOrbit_groupCase_map, hl] at h0
  have h1 := congrArg (fun x : axb.obj (CommAlgCat.of ℚ Ω) => (show AxB Ω from x).b)
    (isConj_one_left.1 h0)
  change f.hom 1 = 0 at h1
  simp at h1

/-- Group case on the `ax + b` group over `ℚ`: `1` is not relatively regular; its orbit is a point
(dimension `0`), while the orbit of `(1, 1) ∈ G(ℚ)` contains the punctured line (dim `≥ 1`).
Catches: a vacuous regularity condition (the point orbit of 1). Catalogue:
nt-def-relatively-regular-element. -/
theorem not_isRelRegular_axb_one :
    ¬ IsRelRegular (𝟙 axb) (𝟙 axb) (1 : axb.obj (CommAlgCat.of ℚ ℚ)) := by
  intro h
  let Ω := AlgebraicClosure ℚ
  let f : CommAlgCat.of ℚ ℚ ⟶ CommAlgCat.of ℚ Ω := CommAlgCat.ofHom (Algebra.ofId ℚ Ω)
  have hle := h Ω f (axbOneOne _)
  let _ := zariskiTopology axb Ω
  have h1 : relOrbit (𝟙 axb) (𝟙 axb) (1 : axb.obj (CommAlgCat.of ℚ ℚ)) f = {1} := by
    rw [relOrbit_groupCase_map, map_one (axb.map f).hom]
    ext g
    exact isConj_one_right
  have hdim0 : topologicalKrullDim (relOrbit (𝟙 axb) (𝟙 axb)
      (1 : axb.obj (CommAlgCat.of ℚ ℚ)) f) ≤ 0 := by
    rw [h1]
    exact topologicalKrullDim_nonpos
  have h12 : (1 : Ω) ≠ 2 := by norm_num
  have hdim1 := one_le_topologicalKrullDim_of_linePt (G := axb) (⟨1, Polynomial.X⟩ : AxB _)
    (O := relOrbit (𝟙 axb) (𝟙 axb) (axbOneOne _) (CommAlgCat.ofHom (Algebra.ofId ℚ Ω)))
    (Set.finite_singleton (0 : Ω)).infinite_compl
    (fun s hs => linePt_mem_relOrbit_axb _ s hs) (s := 1) (t := 2) one_ne_zero two_ne_zero
    (by rw [linePt_axb, linePt_axb]; exact fun h => h12 (congrArg AxB.b h))
  exact absurd (hdim1.trans (hle.trans hdim0)) (by norm_num)

abbrev P := Equiv.Perm (Fin 2)

instance : TopologicalSpace P := ⊥
instance : DiscreteTopology P := ⟨rfl⟩
instance : MeasurableSpace P := ⊤
instance : BorelSpace P := ⟨borel_eq_top_of_discrete.symm⟩
instance : DiscreteMeasurableSpace P := ⟨fun _ => trivial⟩
instance : MeasurableMul P := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance : Fintype (⊤ : Subgroup P) := Fintype.ofFinite _
instance : DiscreteMeasurableSpace (⊤ : Subgroup P) := ⟨fun s => s.toFinite.measurableSet⟩
instance : MeasurableMul (⊤ : Subgroup P) := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance : DiscreteMeasurableSpace (Quotient (QuotientGroup.rightRel (⊤ : Subgroup P))) :=
  ⟨fun s => MeasurableSet.of_discrete (s := Quotient.mk _ ⁻¹' s)⟩

theorem isHaarMeasure_count (X : Type*) [Group X] [Finite X] [TopologicalSpace X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableMul X] :
    (count : Measure X).IsHaarMeasure :=
  { lt_top_of_isCompact := fun _ _ => measure_lt_top _ _
    toIsMulLeftInvariant := inferInstance
    open_pos := fun _ _ h => count_ne_zero_iff.2 h }

theorem integral_count_fin {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (φ : X → ℂ) : ∫ x, φ x ∂count = ∑ x, φ x := by
  rw [integral_fintype .of_finite]
  simp

/-- `S = H = S₂`: `dh`, `dt` counting measures, `dh/dt` the unit mass on the single coset. -/
def haarDataTop : QuotientHaarData P ⊤ where
  dh := count
  isHaarMeasure_dh := isHaarMeasure_count P
  dt := count
  isHaarMeasure_dt := isHaarMeasure_count _
  quot := Measure.dirac (Quotient.mk _ 1)
  weil φ _ _ := by
    rw [integral_dirac, integral_count_fin, integral_count_fin]
    exact (Fintype.sum_bijective (fun t : (⊤ : Subgroup P) => (t : P) * (Quotient.mk _ 1 :
      Quotient (QuotientGroup.rightRel (⊤ : Subgroup P))).out) ((Equiv.mulRight _).bijective.comp
      Subgroup.topEquiv.bijective) _ _ fun _ => rfl).symm

/-- With `H_γ = H` (trivial action, `χ = 1`), the orbital integral is `f(γ)`: it integrates over
the one-point quotient `H_γ \ H` against `dh/dt`, not over `H` against `dh` (giving `2 f(γ)`).
Catches a definition that integrates over H against dh, not over S \ H. Catalogue:
nt-def-relative-orbital-integral. -/
theorem twistedOrbitalIntegral_top (f : P → ℂ) (γ : P) :
    (1 : P →* P × P).twistedOrbitalIntegral haarDataTop 1 γ f = f γ := by
  simp only [MonoidHom.twistedOrbitalIntegral, haarDataTop, integral_dirac,
    MonoidHom.one_apply, Units.val_one, one_mul]
  exact congr_arg f (show (1 : P) * γ * (1 : P)⁻¹ = γ by simp)

/-- `S × (S \ X) ≃ X`, `(q, t) ↦ t · q.out`, for right cosets `S x`. -/
def rightCosetProdEquiv {X : Type*} [Group X] (S : Subgroup X) :
    Quotient (QuotientGroup.rightRel S) × S ≃ X :=
  Equiv.ofBijective (fun p => (p.2 : X) * p.1.out) <| by
    refine ⟨fun ⟨q₁, t₁⟩ ⟨q₂, t₂⟩ h => ?_, fun x => ?_⟩
    · have key : ∀ (q : Quotient (QuotientGroup.rightRel S)) (t : S),
          Quotient.mk _ ((t : X) * q.out) = q := fun q t => by
        conv_rhs => rw [← q.out_eq]
        refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
        simp [mul_inv_rev, S.inv_mem t.2]
      have hq : q₁ = q₂ := by rw [← key q₁ t₁, ← key q₂ t₂]; exact congr_arg _ h
      subst hq
      exact Prod.ext rfl (Subtype.ext (mul_right_cancel h))
    · let q : Quotient (QuotientGroup.rightRel S) := Quotient.mk _ x
      refine ⟨(q, ⟨x * q.out⁻¹, QuotientGroup.rightRel_apply.1 (Quotient.mk_out x)⟩), ?_⟩
      simp

/-- Weil's formula for counting measures on a finite group: `∑_X φ = ∑_{S\X} ∑_S φ(t · q.out)`. -/
theorem sum_eq_sum_rightCoset {X : Type*} [Group X] [Fintype X] (S : Subgroup X) [Fintype S]
    [Fintype (Quotient (QuotientGroup.rightRel S))] (φ : X → ℂ) :
    ∑ x, φ x = ∑ q : Quotient (QuotientGroup.rightRel S), ∑ t : S, φ (t * q.out) := by
  rw [← Fintype.sum_prod_type', ← (rightCosetProdEquiv S).sum_comp]
  rfl

abbrev P3 := Equiv.Perm (Fin 3)

/-- `H_γ` for `γ = (0 1)` in the group case on `S₃`: the centralizer `{1, (0 1)}`. -/
abbrev C3 : Subgroup P3 := Subgroup.centralizer {Equiv.swap 0 1}

instance : TopologicalSpace P3 := ⊥
instance : DiscreteTopology P3 := ⟨rfl⟩
instance : MeasurableSpace P3 := ⊤
instance : BorelSpace P3 := ⟨borel_eq_top_of_discrete.symm⟩
instance : DiscreteMeasurableSpace P3 := ⟨fun _ => trivial⟩
instance : MeasurableMul P3 := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance : DecidablePred (· ∈ C3) := fun _ =>
  decidable_of_iff _ Subgroup.mem_centralizer_singleton_iff.symm
instance : Fintype C3 := Fintype.ofFinite _
instance : DiscreteMeasurableSpace C3 := ⟨fun s => s.toFinite.measurableSet⟩
instance : MeasurableMul C3 := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance : Fintype (Quotient (QuotientGroup.rightRel C3)) := Fintype.ofFinite _
instance : DiscreteMeasurableSpace (Quotient (QuotientGroup.rightRel C3)) :=
  ⟨fun s => MeasurableSet.of_discrete (s := Quotient.mk _ ⁻¹' s)⟩

/-- The stabilizer `C3` has order two and three right cosets. -/
theorem card_C3 :
    Fintype.card C3 = 2 ∧ Fintype.card (Quotient (QuotientGroup.rightRel C3)) = 3 := by
  have h2 : Fintype.card C3 = 2 := by
    rw [Fintype.card_subtype]
    decide
  refine ⟨h2, ?_⟩
  have := Fintype.card_congr (rightCosetProdEquiv C3)
  rw [Fintype.card_prod, h2, Fintype.card_perm, Fintype.card_fin] at this
  simp only [Nat.factorial] at this
  omega

/-- Quotient Haar data on the finite (discrete, locally compact) group `H = S₃` modulo
`S = Z((0 1)) = {1, (0 1)}`: `dh`, `dt` counting measures, `dh/dt` counting measure on the three
cosets `S \ H`; Weil's formula is the coset decomposition `H = ⊔_{q} S · q.out`. -/
def haarDataC3 : QuotientHaarData P3 C3 where
  dh := count
  isHaarMeasure_dh := isHaarMeasure_count P3
  dt := count
  isHaarMeasure_dt := isHaarMeasure_count _
  quot := count
  weil φ _ _ := by
    simp only [integral_count_fin]
    exact sum_eq_sum_rightCoset C3 φ

/-- `ℝˣ` carries the Borel σ-algebra of its topology (`Units.val` is an embedding). -/
instance : BorelSpace ℝˣ :=
  ⟨by
    rw [Units.isEmbedding_val₀.eq_induced, borel_comap, BorelSpace.measurable_eq (α := ℝ)]
    rfl⟩

/-- The stabilizer `H_γ = ℝˣ` (all of `H`) of any `γ` in the group case for `GL_1(ℝ)`. -/
abbrev SGL1 : Subgroup ℝˣ := ⊤

/-- `ℝˣ ≃ᵐ SGL1`, `h ↦ ⟨h, trivial⟩`. -/
def toSGL1 : ℝˣ ≃ᵐ SGL1 where
  toFun h := ⟨h, Subgroup.mem_top h⟩
  invFun t := t
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_id.subtype_mk
  measurable_invFun := measurable_subtype_coe

instance : Subsingleton (Quotient (QuotientGroup.rightRel SGL1)) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ =>
    Quotient.sound (QuotientGroup.rightRel_apply.2 (Subgroup.mem_top _))⟩

/-- Quotient Haar data at the real place `v = ∞`, group case for `G = GL_1`: `H = Δ(G)(ℝ) ≅ ℝˣ`
acts on `G(ℝ) = ℝˣ` by (trivial) conjugation, so `S = H_γ = ℝˣ` for every `γ`; `dh` is the Haar
measure of `ℝˣ`, `dt` its transport to `S`, `dh/dt` the Dirac mass on the point `S \ H`, and
Weil's formula is the right invariance of `dh`. -/
def haarDataGL1Real : QuotientHaarData ℝˣ SGL1 where
  dh := haar
  isHaarMeasure_dh := inferInstance
  dt := map toSGL1 haar
  isHaarMeasure_dt :=
    (Subgroup.topEquiv (G := ℝˣ)).symm.isHaarMeasure_map haar
      (continuous_id.subtype_mk _) continuous_subtype_val
  quot := dirac (Quotient.mk _ 1)
  weil φ _ _ := by
    rw [integral_dirac' _ _ StronglyMeasurable.of_subsingleton_dom,
      toSGL1.measurableEmbedding.integral_map]
    change _ = ∫ h, φ (h * _) ∂haar
    simp_rw [mul_comm _ (Quotient.out _)]
    exact (integral_mul_left_eq_self φ _).symm

/-- `ℝˣ` is second countable (`Units.val` is an embedding into `ℝ`), so that
`BorelSpace (ℝˣ × ℝˣ)` resolves. -/
instance : SecondCountableTopology ℝˣ := Units.isEmbedding_val₀.secondCountableTopology

/-- `H_1 = Δ(ℝˣ) ≤ ℝˣ × ℝˣ`, the stabilizer of `γ = 1` under `(a, b) · g = a g b⁻¹`. -/
abbrev SPair : Subgroup (ℝˣ × ℝˣ) := ((MonoidHom.id ℝˣ).prod (MonoidHom.id ℝˣ)).range

/-- `ℝˣ ≃* H_1`, `a ↦ (a, a)`. -/
def toSPair : ℝˣ ≃* SPair where
  toFun a := ⟨(a, a), a, rfl⟩
  invFun t := (t : ℝˣ × ℝˣ).1
  left_inv _ := rfl
  right_inv := by rintro ⟨_, a, rfl⟩; rfl
  map_mul' _ _ := rfl

/-- `toSPair` as a measurable equivalence. -/
def measurableEquivSPair : ℝˣ ≃ᵐ SPair where
  toEquiv := toSPair.toEquiv
  measurable_toFun := (measurable_id.prodMk measurable_id).subtype_mk
  measurable_invFun := measurable_fst.comp measurable_subtype_coe

instance : MeasurableMul SPair :=
  ⟨fun c => ((measurable_const_mul (c : ℝˣ × ℝˣ)).comp measurable_subtype_coe).subtype_mk,
    fun c => ((measurable_mul_const (c : ℝˣ × ℝˣ)).comp measurable_subtype_coe).subtype_mk⟩

/-- The Haar measure of `ℝˣ` transported to `H_1` along `a ↦ (a, a)`. -/
def dtPair : Measure SPair := map measurableEquivSPair haar

instance : dtPair.IsHaarMeasure :=
  toSPair.isHaarMeasure_map haar ((continuous_id.prodMk continuous_id).subtype_mk _)
    (continuous_fst.comp continuous_subtype_val)

/-- The right cosets `H_1 \ (ℝˣ × ℝˣ)`. -/
abbrev QPair := Quotient (QuotientGroup.rightRel SPair)

/-- `b ↦ H_1 (1, b)`, a bijection `ℝˣ ≃ H_1 \ (ℝˣ × ℝˣ)`. -/
def classPair (b : ℝˣ) : QPair := Quotient.mk _ (1, b)

/-- `H_1 (x₁, x₂) = H_1 (1, x₁⁻¹ x₂)`. -/
theorem mk_eq_classPair (x : ℝˣ × ℝˣ) : (Quotient.mk _ x : QPair) = classPair (x.1⁻¹ * x.2) :=
  Quotient.sound (QuotientGroup.rightRel_apply.2 ⟨x.1⁻¹, Prod.ext (by simp) (by simp)⟩)

theorem classPair_injective : Function.Injective classPair := fun b b' h => by
  obtain ⟨a, ha⟩ := QuotientGroup.rightRel_apply.1 (Quotient.exact h)
  have h1 := congrArg Prod.fst ha
  have h2 := congrArg Prod.snd ha
  simp only [MonoidHom.prod_apply, MonoidHom.id_apply, Prod.fst_mul, Prod.fst_inv, mul_one,
    inv_one, Prod.snd_mul, Prod.snd_inv] at h1 h2
  rw [h1] at h2
  exact (mul_inv_eq_one.1 h2.symm).symm

/-- `b ↦ H_1 (1, b)` is a measurable embedding (the preimage of its image of `s` in `ℝˣ × ℝˣ` is
`{x | x₁⁻¹ x₂ ∈ s}`). -/
theorem measurableEmbedding_classPair : MeasurableEmbedding classPair where
  injective := classPair_injective
  measurable := measurable_quotient_mk''.comp (measurable_const.prodMk measurable_id)
  measurableSet_image' s hs := by
    refine measurableSet_quotient.2 ?_
    have : (Quotient.mk'' ⁻¹' (classPair '' s) : Set (ℝˣ × ℝˣ)) =
        (fun x => x.1⁻¹ * x.2) ⁻¹' s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      refine ⟨fun ⟨b, hb, hbx⟩ => ?_, fun hx => ⟨_, hx, (mk_eq_classPair x).symm⟩⟩
      rwa [← classPair_injective (hbx.trans (mk_eq_classPair x))]
    rw [this]
    exact (measurable_fst.inv.mul measurable_snd) hs

/-- The inner integral of Weil's formula does not depend on the coset representative. -/
theorem integral_out_pair (φ : ℝˣ × ℝˣ → ℂ) (x : ℝˣ × ℝˣ) :
    ∫ t, φ (↑t * (Quotient.mk _ x : QPair).out) ∂dtPair = ∫ t, φ (↑t * x) ∂dtPair := by
  have hx := QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel SPair) x)
  let s : SPair := ⟨x * (Quotient.mk _ x : QPair).out⁻¹, hx⟩
  have : ∀ t : SPair, (t : ℝˣ × ℝˣ) * (Quotient.mk _ x : QPair).out = ↑(s⁻¹ * t) * x := fun t => by
    change _ = (x * (Quotient.mk _ x : QPair).out⁻¹)⁻¹ * ↑t * x
    rw [mul_inv_rev, inv_inv, mul_right_comm _ (t : ℝˣ × ℝˣ) x, inv_mul_cancel_right, mul_comm]
  simp_rw [this]
  exact integral_mul_left_eq_self (μ := dtPair) (fun t : SPair => φ (↑t * x)) s⁻¹

/-- Quotient Haar data at the real place `v = ∞` in Definition 12.19's setting, for `G = GL_1` and
`H = G × G` acting on `G(ℝ) = ℝˣ` by `(a, b) · g = a g b⁻¹`, at `γ = 1`: `S = H_1 = H°_1 = Δ(ℝˣ)`,
`dh` the Haar measure `haar × haar` of `ℝˣ × ℝˣ`, `dt` the Haar measure of `ℝˣ` transported to
`H_1`, and `dh/dt` the push-forward of Haar measure on `ℝˣ` along `b ↦ H_1 (1, b)`
(`H_1 \ H ≅ ℝˣ`). Weil's formula is Fubini after the shear `(a, b) ↦ (a, a b)`. -/
def haarDataGL1Pair : QuotientHaarData (ℝˣ × ℝˣ) SPair where
  dh := (haar : Measure ℝˣ).prod haar
  isHaarMeasure_dh := inferInstance
  dt := dtPair
  isHaarMeasure_dt := inferInstance
  quot := map classPair haar
  weil φ hφ hc := by
    rw [measurableEmbedding_classPair.integral_map]
    simp only [classPair]
    simp_rw [integral_out_pair]
    simp only [dtPair, integral_map_equiv]
    have hmp := measurePreserving_prod_mul (haar : Measure ℝˣ) (haar : Measure ℝˣ)
    have hme := (MeasurableEquiv.shearMulRight ℝˣ).measurableEmbedding
    have hint : Integrable φ ((haar : Measure ℝˣ).prod haar) :=
      hφ.integrable_of_hasCompactSupport hc
    rw [← hmp.integral_comp hme, integral_prod_symm (fun z : ℝˣ × ℝˣ => φ (z.1, z.1 * z.2))
      ((hmp.integrable_comp_emb hme).2 hint)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b =>
      integral_congr_ae (Filter.Eventually.of_forall fun a => ?_))
    exact congrArg φ (Prod.ext (mul_one a).symm rfl)

/-- Weil's formula pins the quotient measure (characterisation 2): on `S₃` modulo
`C3 = {1, (0 1)}`, any quotient Haar data with counting `dh` and `dt` has counting `dh/dt`
(Weil at the indicator of a right coset `q` gives `2 = 2 · dh/dt {q}`).
Catches: a QuotientHaarData whose quotient measure Weil's law does not constrain.
Catalogue: nt-def-relative-orbital-integral. -/
theorem quot_eq_count_of_C3 (μ : QuotientHaarData P3 C3) (hh : μ.dh = count)
    (ht : μ.dt = count) : μ.quot = count := by
  classical
  let Q := Quotient (QuotientGroup.rightRel C3)
  have hmk : ∀ (q : Q) (t : C3), (Quotient.mk _ ((t : P3) * q.out) : Q) = q := fun q t => by
    conv_rhs => rw [← q.out_eq]
    refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
    simp [mul_inv_rev, C3.inv_mem t.2]
  refine Measure.ext_iff_singleton.2 fun q => ?_
  let φ : P3 → ℂ := fun x => if (Quotient.mk _ x : Q) = q then 1 else 0
  have hin : ∀ q' : Q, ∑ t : C3, φ (t * q'.out) = Set.indicator {q} (fun _ => (2 : ℂ)) q' := by
    intro q'
    simp only [φ, hmk, Set.indicator, Set.mem_singleton_iff]
    split_ifs
    · simp [card_C3.1]
    · simp
  have hw := μ.weil φ continuous_of_discreteTopology (Set.toFinite _).isCompact
  simp only [hh, ht, integral_count_fin] at hw
  rw [sum_eq_sum_rightCoset C3] at hw
  simp only [hin] at hw
  rw [integral_indicator_const _ (measurableSet_singleton q)] at hw
  simp only [Set.indicator, Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hw
  rw [count_singleton]
  have h2 : (μ.quot.real {q} : ℂ) = 1 := by
    rw [Complex.real_smul] at hw
    have := hw.symm
    field_simp at this ⊢
    linear_combination this
  have h3 : (μ.quot {q}).toReal = 1 := by exact_mod_cast h2
  exact (ENNReal.toReal_eq_one_iff _).1 h3

/-- `C3 h ↦ h⁻¹ (0 1) h` on `C3 \ S₃`, well defined since `C3` centralizes `(0 1)`. -/
def conjSwap : Quotient (QuotientGroup.rightRel C3) → P3 :=
  Quotient.lift (fun h : P3 => h⁻¹ * Equiv.swap 0 1 * h) fun a b hab => by
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ C3, b = t * a :=
      ⟨b * a⁻¹, QuotientGroup.rightRel_apply.1 hab, by group⟩
    have hts : t * Equiv.swap 0 1 = Equiv.swap 0 1 * t :=
      Subgroup.mem_centralizer_singleton_iff.1 ht
    calc a⁻¹ * Equiv.swap 0 1 * a = a⁻¹ * (t⁻¹ * (t * Equiv.swap 0 1)) * a := by group
      _ = (t * a)⁻¹ * Equiv.swap 0 1 * (t * a) := by rw [hts]; group

/-- `C3 h ↦ h⁻¹ (0 1) h` is injective (its fibres are the cosets of the centralizer). -/
theorem conjSwap_injective : Function.Injective conjSwap := by
  intro a b hab
  induction a using Quotient.inductionOn with | h a => ?_
  induction b using Quotient.inductionOn with | h b => ?_
  refine Quotient.sound
    (QuotientGroup.rightRel_apply.2 (Subgroup.mem_centralizer_singleton_iff.2 ?_))
  change a⁻¹ * Equiv.swap 0 1 * a = b⁻¹ * Equiv.swap 0 1 * b at hab
  calc b * a⁻¹ * Equiv.swap 0 1 = b * (a⁻¹ * Equiv.swap 0 1 * a) * a⁻¹ := by group
    _ = Equiv.swap 0 1 * (b * a⁻¹) := by rw [hab]; group

/-- Every conjugate of `(0 1)` in `S₃` is a transposition. -/
theorem conj_swap_mem (h : P3) :
    h⁻¹ * Equiv.swap 0 1 * h ∈ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} : Finset P3) := by
  revert h
  decide

/-- `C3 \ S₃ → S₃`, `C3 h ↦ h⁻¹ (0 1) h`, is a bijection onto the three transpositions. -/
theorem image_conjSwap :
    Finset.univ.image conjSwap = {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    induction q using Quotient.inductionOn with | h h => ?_
    exact conj_swap_mem h
  · rw [Finset.card_image_of_injective _ conjSwap_injective, Finset.card_univ, card_C3.2]
    decide

/-- Group case on `S₃`, `γ = (0 1)`, `H_γ = C3`, counting measures and `χ = 1`: the orbital integral
is the sum of `f` over the conjugacy class of transpositions.
Catches: the integrand at h · γ instead of h⁻¹ · γ; a wrong quotient. Catalogue:
nt-def-relative-orbital-integral. -/
theorem twistedOrbitalIntegral_S3 (f : P3 → ℂ) :
    ((MonoidHom.id P3).prod (MonoidHom.id P3)).twistedOrbitalIntegral haarDataC3 1
      (Equiv.swap 0 1) f = f (Equiv.swap 0 1) + f (Equiv.swap 0 2) + f (Equiv.swap 1 2) := by
  have hq : ∀ q : Quotient (QuotientGroup.rightRel C3),
      q.out⁻¹ * Equiv.swap 0 1 * q.out⁻¹⁻¹ = conjSwap q := fun q => by
    conv_rhs => rw [← q.out_eq]
    rw [inv_inv]
    rfl
  simp only [MonoidHom.twistedOrbitalIntegral, haarDataC3, integral_count_fin,
    MonoidHom.one_apply, Units.val_one, one_mul]
  change ∑ q : Quotient (QuotientGroup.rightRel C3), f (q.out⁻¹ * Equiv.swap 0 1 * q.out⁻¹⁻¹) = _
  simp only [hq]
  rw [← Finset.sum_image (f := f) fun a _ b _ h => conjSwap_injective h, image_conjSwap,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

/-- `H_γ` for `γ = (0 1 2)` in the group case on `S₃`: the centralizer `A₃`. -/
abbrev A3 : Subgroup P3 := Subgroup.centralizer {finRotate 3}

instance : DecidablePred (· ∈ A3) := fun _ =>
  decidable_of_iff _ Subgroup.mem_centralizer_singleton_iff.symm
instance : Fintype A3 := Fintype.ofFinite _
instance : DiscreteMeasurableSpace A3 := ⟨fun s => s.toFinite.measurableSet⟩
instance : MeasurableMul A3 := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance : Fintype (Quotient (QuotientGroup.rightRel A3)) := Fintype.ofFinite _
instance : DiscreteMeasurableSpace (Quotient (QuotientGroup.rightRel A3)) :=
  ⟨fun s => MeasurableSet.of_discrete (s := Quotient.mk _ ⁻¹' s)⟩

/-- The stabilizer `A3` has order three and two right cosets. -/
theorem card_A3 :
    Fintype.card A3 = 3 ∧ Fintype.card (Quotient (QuotientGroup.rightRel A3)) = 2 := by
  have h3 : Fintype.card A3 = 3 := by
    rw [Fintype.card_subtype]
    decide
  refine ⟨h3, ?_⟩
  have := Fintype.card_congr (rightCosetProdEquiv A3)
  rw [Fintype.card_prod, h3, Fintype.card_perm, Fintype.card_fin] at this
  simp only [Nat.factorial] at this
  omega

/-- Quotient Haar data on `H = S₃` modulo `S = Z((0 1 2)) = A₃`: counting measures throughout. -/
def haarDataA3 : QuotientHaarData P3 A3 where
  dh := count
  isHaarMeasure_dh := isHaarMeasure_count P3
  dt := count
  isHaarMeasure_dt := isHaarMeasure_count _
  quot := count
  weil φ _ _ := by
    simp only [integral_count_fin]
    exact sum_eq_sum_rightCoset A3 φ

/-- The sign character `S₃ → {±1} ⊆ ℂˣ`. -/
def signChar : P3 →* ℂˣ := (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)).comp Equiv.Perm.sign

/-- Changing the representative within a right coset of `A₃` changes neither the sign nor
`h⁻¹ (0 1 2) h`. -/
theorem sign_conj_eq_of_rightRel_A3 :
    ∀ x y : P3, x * y⁻¹ * finRotate 3 = finRotate 3 * (x * y⁻¹) →
      Equiv.Perm.sign y = Equiv.Perm.sign x ∧
        y⁻¹ * finRotate 3 * y = x⁻¹ * finRotate 3 * x := by
  decide

/-- Group case on `S₃`, `γ = (0 1 2)`, `S = H_γ = A₃`, counting measures and `χ = sign` (trivial on
`A₃`): the orbital integral is `f(γ) - f(γ⁻¹)`, from the cosets of `1` and of `(0 1)`.
Catches: dropping χ, or χ evaluated off the coset. Catalogue: nt-def-relative-orbital-integral. -/
theorem twistedOrbitalIntegral_S3_sign (f : P3 → ℂ) :
    ((MonoidHom.id P3).prod (MonoidHom.id P3)).twistedOrbitalIntegral haarDataA3 signChar
      (finRotate 3) f = f (finRotate 3) - f (finRotate 3)⁻¹ := by
  let Q := Quotient (QuotientGroup.rightRel A3)
  have hq : ∀ x : P3, ((signChar (Quotient.mk _ x : Q).out : ℂˣ) : ℂ) *
      f ((Quotient.mk _ x : Q).out⁻¹ * finRotate 3 * (Quotient.mk _ x : Q).out⁻¹⁻¹) =
      (signChar x : ℂ) * f (x⁻¹ * finRotate 3 * x) := fun x => by
    obtain ⟨hs, hc⟩ := sign_conj_eq_of_rightRel_A3 x (Quotient.mk _ x : Q).out
      (Subgroup.mem_centralizer_singleton_iff.1
        (QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel A3) x)))
    simp only [signChar, MonoidHom.comp_apply, hs, inv_inv, hc]
  have hne : (Quotient.mk _ 1 : Q) ≠ Quotient.mk _ (Equiv.swap 0 1) := fun h => by
    have := Subgroup.mem_centralizer_singleton_iff.1
      (QuotientGroup.rightRel_apply.1 (Quotient.exact h))
    revert this
    decide
  have huniv : (Finset.univ : Finset Q) = {Quotient.mk _ 1, Quotient.mk _ (Equiv.swap 0 1)} :=
    (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, card_A3.2])).symm
  simp only [MonoidHom.twistedOrbitalIntegral, haarDataA3, integral_count_fin]
  change ∑ q : Q, ((signChar q.out : ℂˣ) : ℂ) * f (q.out⁻¹ * finRotate 3 * q.out⁻¹⁻¹) = _
  rw [huniv, Finset.sum_pair hne, hq, hq]
  have h1 : (Equiv.swap 0 1 : P3) * finRotate 3 * Equiv.swap 0 1 = (finRotate 3)⁻¹ := by
    decide
  simp [signChar, h1, sub_eq_add_neg]

end AlgebraicGroup.Sanity
