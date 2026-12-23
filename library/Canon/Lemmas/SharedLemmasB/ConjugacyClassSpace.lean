/-
The two spaces of conjugacy classes of homomorphisms are the same.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Goldman.LiouvilleMeasure

/-!
# Two spaces of conjugacy classes of homomorphisms

For a group `Γ` and a topological group `G` the classes of the homomorphisms from `Γ` to `G` up to
conjugation in `G` occur twice: as `CharacterVariety.HomConj`, with the topology of
`Goldman.homConjTopology`, and as `FockGoncharov.ConjClassSpace`, where only homomorphisms with a
given property are taken.  Without a condition the two spaces are homeomorphic, and for a condition
that is stable under conjugation the second is a subspace of the first.

## Main statements

* `SharedLemmasB.ConjugacyClassSpace.exists_homeomorph`: the case without a condition.
* `SharedLemmasB.ConjugacyClassSpace.exists_isEmbedding`: a condition that is stable under
  conjugation.
-/

namespace SharedLemmasB.ConjugacyClassSpace

open CharacterVariety (HomConj)
open FockGoncharov (ConjClassSpace RepSubspace conjClass conjSetoid)

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace G]

/-- The class in the second space of a homomorphism given by its values. -/
private noncomputable def toHomConj (P : (Γ →* G) → Prop) : ConjClassSpace P → HomConj Γ G :=
  Quotient.lift (fun f : RepSubspace P => HomConj.mk f.2.choose) fun f f' ⟨g, hg⟩ => by
    refine Quotient.sound ⟨g, MonoidHom.ext fun γ => ?_⟩
    have h := congrFun f.2.choose_spec.2 γ
    have h' := congrFun f'.2.choose_spec.2 γ
    exact h'.trans ((hg γ).trans (by rw [← h]; rfl))

private theorem toHomConj_conjClass {P : (Γ →* G) → Prop} (ρ : Γ →* G) (h : P ρ) :
    toHomConj P (conjClass ρ h) = HomConj.mk ρ := by
  have h' : ∃ σ : Γ →* G, P σ ∧ ⇑σ = ⇑ρ := ⟨ρ, h, rfl⟩
  exact congrArg HomConj.mk (DFunLike.coe_injective h'.choose_spec.2)

private theorem exists_conjClass {P : (Γ →* G) → Prop} (x : ConjClassSpace P) :
    ∃ ρ, ∃ h : P ρ, conjClass ρ h = x := by
  refine Quotient.inductionOn x fun f => ?_
  obtain ⟨f, ρ, h, rfl⟩ := f
  exact ⟨ρ, h, rfl⟩

private theorem injective_toHomConj (P : (Γ →* G) → Prop) : Function.Injective (toHomConj P) := by
  intro x y hxy
  obtain ⟨ρ, h, rfl⟩ := exists_conjClass x
  obtain ⟨σ, h', rfl⟩ := exists_conjClass y
  rw [toHomConj_conjClass, toHomConj_conjClass] at hxy
  obtain ⟨g, hg⟩ := Quotient.exact hxy
  exact Quotient.sound ⟨g, fun γ => DFunLike.congr_fun hg γ⟩

private theorem continuous_toHomConj (P : (Γ →* G) → Prop) :
    letI := Goldman.homConjTopology Γ G
    Continuous (toHomConj P) := by
  let := Goldman.homTopology Γ G
  let := Goldman.homConjTopology Γ G
  have hc : Continuous fun f : RepSubspace P => f.2.choose := by
    refine continuous_induced_rng.2 ?_
    have : (fun φ : Γ →* G => (φ : Γ → G)) ∘ (fun f : RepSubspace P => f.2.choose) =
        Subtype.val := funext fun f => f.2.choose_spec.2
    rw [this]
    exact continuous_subtype_val
  exact Continuous.quotient_lift (continuous_coinduced_rng.comp hc) _

/-- **The two spaces of conjugacy classes** of the homomorphisms from a group to a group with a
topology are homeomorphic, the class of a homomorphism going to its class. -/
theorem exists_homeomorph (Γ G : Type*) [Group Γ] [Group G] [TopologicalSpace G] :
    letI := Goldman.homConjTopology Γ G
    ∃ e : ConjClassSpace (fun _ : Γ →* G => True) ≃ₜ HomConj Γ G,
      ∀ ρ : Γ →* G, e (conjClass ρ trivial) = HomConj.mk ρ := by
  let := Goldman.homTopology Γ G
  let := Goldman.homConjTopology Γ G
  have hρ : Continuous fun ρ : Γ →* G => conjClass (P := fun _ => True) ρ trivial :=
    continuous_quotient_mk'.comp (continuous_induced_dom.subtype_mk _)
  let g : HomConj Γ G → ConjClassSpace (fun _ : Γ →* G => True) :=
    Quotient.lift (fun ρ => conjClass ρ trivial) fun ρ σ ⟨a, ha⟩ =>
      Quotient.sound ⟨a, fun γ => DFunLike.congr_fun ha γ⟩
  have hg : Continuous g := continuous_coinduced_dom.2 hρ
  have hl : Function.LeftInverse g (toHomConj _) := fun x => by
    obtain ⟨ρ, h, rfl⟩ := exists_conjClass x
    rw [toHomConj_conjClass]
    rfl
  have hr : Function.RightInverse g (toHomConj _) := fun x => by
    refine Quotient.inductionOn x fun ρ => ?_
    exact toHomConj_conjClass ρ trivial
  exact ⟨⟨⟨toHomConj _, g, hl, hr⟩, continuous_toHomConj _, hg⟩,
    fun ρ => toHomConj_conjClass ρ trivial⟩

/-- **A condition that is stable under conjugation** gives a subspace: the space of the classes of
the homomorphisms with this property is embedded in the space of all classes, and its image
consists of the classes of these homomorphisms. -/
theorem exists_isEmbedding [ContinuousMul G] (P : (Γ →* G) → Prop)
    (hP : ∀ (ρ : Γ →* G) (g : G), P ρ → P ((MulAut.conj g).toMonoidHom.comp ρ)) :
    letI := Goldman.homConjTopology Γ G
    ∃ e : ConjClassSpace P → HomConj Γ G, Topology.IsEmbedding e ∧
      (∀ ρ h, e (conjClass ρ h) = HomConj.mk ρ) ∧ Set.range e = HomConj.mk '' {ρ | P ρ} := by
  let := Goldman.homTopology Γ G
  let := Goldman.homConjTopology Γ G
  refine ⟨toHomConj P, ⟨⟨le_antisymm ?_ fun U hU => ?_⟩, injective_toHomConj P⟩,
    toHomConj_conjClass, ?_⟩
  · exact continuous_iff_le_induced.1 (continuous_toHomConj P)
  · obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 (hU.preimage continuous_quotient_mk')
    let W : Set (Γ →* G) := {ρ | ∃ g : G, (fun γ => g * ρ γ * g⁻¹) ∈ V}
    have hW : IsOpen W := by
      have : W = ⋃ g : G, {ρ : Γ →* G | (fun γ => g * ρ γ * g⁻¹) ∈ V} := by
        ext ρ; simp [W]
      rw [this]
      refine isOpen_iUnion fun g => hV.preimage (continuous_pi fun γ => ?_)
      have h1 : Continuous fun ρ : Γ →* G => ρ γ := (continuous_apply γ).comp continuous_induced_dom
      exact (continuous_const.mul h1).mul continuous_const
    have hsat : HomConj.mk ⁻¹' (HomConj.mk '' W) = W := by
      refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
      rintro ρ ⟨σ, ⟨g, hg⟩, hσ⟩
      obtain ⟨a, ha⟩ := Quotient.exact hσ
      refine ⟨g * a⁻¹, ?_⟩
      convert hg using 2 with γ
      have := DFunLike.congr_fun ha γ
      rw [this]
      change g * a⁻¹ * (a * σ γ * a⁻¹) * (g * a⁻¹)⁻¹ = g * σ γ * g⁻¹
      group
    refine isOpen_induced_iff.2 ⟨HomConj.mk '' W, ?_, ?_⟩
    · refine isOpen_coinduced.2 ?_
      rw [hsat]
      exact hW
    · ext x
      obtain ⟨ρ, h, rfl⟩ := exists_conjClass x
      rw [Set.mem_preimage, toHomConj_conjClass, ← Set.mem_preimage, hsat]
      have key : ∀ (σ : Γ →* G) (hσ : P σ), conjClass σ hσ ∈ U ↔ ⇑σ ∈ V := fun σ hσ => by
        have := Set.ext_iff.1 hVU ⟨σ, σ, hσ, rfl⟩
        exact this.symm
      constructor
      · rintro ⟨g, hg⟩
        have h2 := (key _ (hP ρ g h)).2 hg
        have h3 : conjClass ρ h = conjClass _ (hP ρ g h) := Quotient.sound ⟨g, fun γ => rfl⟩
        rwa [h3]
      · intro hx
        exact ⟨1, by simpa using (key ρ h).1 hx⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨ρ, h, rfl⟩ := exists_conjClass x
      exact ⟨ρ, h, (toHomConj_conjClass ρ h).symm⟩
    · rintro _ ⟨ρ, h, rfl⟩
      exact ⟨conjClass ρ h, toHomConj_conjClass ρ h⟩

end SharedLemmasB.ConjugacyClassSpace
