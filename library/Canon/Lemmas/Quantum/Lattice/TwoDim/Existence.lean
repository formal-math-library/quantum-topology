/-
Cone data of a symmetric state from two strips in the upper half plane.
-/
import Canon.Lemmas.Quantum.Lattice.TwoDim.Blocks
import Canon.Lemmas.Quantum.Lattice.TwoDim.IndexData

/-!
# The upper strips

Let `π'` be a representation, `τ` an automorphism preserving the blocks of a cone decomposition
and equal to `τL`, `τR` on the two halves of the inner cone, and let `π' ∘ τ` be invariant under
an on-site action.  Then the half-plane action leaves of `π'`, outside the inner cone, a
representation with a vector that is a product over two strips and the rest of their surroundings;
any pair of automorphisms of the strips reproducing it gives cone data for `π' ∘ τ`.

## Main results

* `Quantum.Lattice.ConeBlocks.exists_product_vector`: the vector.
* `Quantum.Lattice.ConeBlocks.exists_coneData`: the cone data.
-/

open scoped InnerProductSpace

universe u v

namespace StarAlgHom

variable {B : Type*} [CStarAlgebra B] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {f g : B ≃⋆ₐ[ℂ] B}

/-- An implementer of `τ⁻¹ f τ` after composing with `τ` is one of `f`. -/
theorem IsImplementer.of_comp {τ : B ≃⋆ₐ[ℂ] B} {u : unitary (H →L[ℂ] H)}
    (h : (π.comp (τ : B →⋆ₐ[ℂ] B)).IsImplementer (τ⁻¹ * f * τ) u) : π.IsImplementer f u :=
  fun a => by
    have := h (τ.symm a)
    change π (τ (τ.symm (f (τ (τ.symm a))))) = _ * π (τ (τ.symm a)) * _ at this
    simpa only [StarAlgEquiv.apply_symm_apply] using this

/-- An implementer of `f` is one of `τ⁻¹ f τ` after composing with `τ`. -/
theorem IsImplementer.comp {τ : B ≃⋆ₐ[ℂ] B} {u : unitary (H →L[ℂ] H)}
    (h : π.IsImplementer f u) : (π.comp (τ : B →⋆ₐ[ℂ] B)).IsImplementer (τ⁻¹ * f * τ) u :=
  fun a => by
    show π (τ (τ.symm (f (τ a)))) = _
    rw [StarAlgEquiv.apply_symm_apply]
    exact h (τ a)

end StarAlgHom

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- The blocks: the upper set `U`, the halves `CL`, `CR` of the inner cone, their surroundings
`L`, `R` with the wider halves `KL`, `KR`, and the upper set `T` around the outer part of `U`. -/
structure ConeBlocks (V : Type*) where
  /-- The upper set. -/
  U : Set V
  /-- The left half of the inner cone. -/
  CL : Set V
  /-- The right half of the inner cone. -/
  CR : Set V
  /-- The left surroundings of the inner cone. -/
  L : Set V
  /-- The right surroundings of the inner cone. -/
  R : Set V
  /-- The upper region holding both strips. -/
  T : Set V
  /-- The left half of the outer cone. -/
  KL : Set V
  /-- The right half of the outer cone. -/
  KR : Set V
  CL_subset : CL ⊆ L
  CR_subset : CR ⊆ R
  disjoint : Disjoint L R
  disjoint_K : Disjoint KL KR
  outer_subset : U \ (CL ∪ CR) ⊆ T
  T_subset : T ⊆ U
  CL_subset_K : CL ⊆ KL
  CR_subset_K : CR ⊆ KR
  stripL_subset : T ∩ L ⊆ KL
  stripR_subset : T ∩ R ⊆ KR

namespace ConeBlocks

variable (B : ConeBlocks V)

/-- The sites of `U` outside the inner cone. -/
def outer : Set V := B.U \ (B.CL ∪ B.CR)

/-- The upper region away from both strips. -/
def top : Set V := B.T \ (B.L ∪ B.R)

omit [DecidableEq V] in
theorem disjoint_CL_CR : Disjoint B.CL B.CR :=
  B.disjoint.mono B.CL_subset B.CR_subset

omit [DecidableEq V] in
theorem disjoint_CL_outer : Disjoint B.CL B.outer :=
  Set.disjoint_left.2 fun _ hx hx' => hx'.2 (Or.inl hx)

omit [DecidableEq V] in
theorem disjoint_CR_outer : Disjoint B.CR B.outer :=
  Set.disjoint_left.2 fun _ hx hx' => hx'.2 (Or.inr hx)

/-- The automorphisms of a decomposition: `σ` preserves the surroundings and the strips, `τ` the
blocks, and on the halves of the inner cone `τ` is `τL`, `τR`. -/
structure IsSplitting (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (B : ConeBlocks V)
    (σ τ τL τR : A ≃⋆ₐ[ℂ] A) : Prop where
  σ_L : σ ∈ hι.blockPreserving B.L
  σ_R : σ ∈ hι.blockPreserving B.R
  σ_top : σ ∈ hι.blockPreserving B.top
  τ_CL : τ ∈ hι.blockPreserving B.CL
  τ_CR : τ ∈ hι.blockPreserving B.CR
  τ_outer : τ ∈ hι.blockPreserving B.outer
  τ_lower : τ ∈ hι.blockPreserving (B.Uᶜ \ (B.CL ∪ B.CR))
  τ_KL : τ ∈ hι.blockPreserving B.KL ∧ τ ∈ hι.blockPreserving B.KLᶜ
  τ_KR : τ ∈ hι.blockPreserving B.KR ∧ τ ∈ hι.blockPreserving B.KRᶜ
  τL_mem : τL ∈ hι.supportedAut B.CL
  τR_mem : τR ∈ hι.supportedAut B.CR
  τL_eq : ∀ a ∈ hι.regionAlgebra B.CL, τ a = τL a
  τR_eq : ∀ a ∈ hι.regionAlgebra B.CR, τ a = τR a

variable {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {B} {σ τ τL τR : A ≃⋆ₐ[ℂ] A}
  {G : Type*} [Group G] {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {β βU βL βR : G → A ≃⋆ₐ[ℂ] A}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}

/-- The part of the transported half-plane action inside the inner cone, on one side. -/
def innerPart (τS : A ≃⋆ₐ[ℂ] A) (βS : G → A ≃⋆ₐ[ℂ] A) (g : G) : A ≃⋆ₐ[ℂ] A :=
  τS * βS g * τS⁻¹

/-- The part of the transported half-plane action outside the inner cone. -/
def outerPart (τ τL τR : A ≃⋆ₐ[ℂ] A) (βU βL βR : G → A ≃⋆ₐ[ℂ] A) (g : G) : A ≃⋆ₐ[ℂ] A :=
  (innerPart τL βL g * innerPart τR βR g)⁻¹ * (τ * βU g * τ⁻¹)

theorem innerPart_mem {P Γ : Set V} {τS : A ≃⋆ₐ[ℂ] A} {βS : G → A ≃⋆ₐ[ℂ] A}
    (hτ : τS ∈ hι.supportedAut P) (hβ : hι.IsOnSiteAction U Γ βS) (hΓ : Γ ⊆ P) (g : G) :
    innerPart τS βS g ∈ hι.supportedAut P :=
  mul_mem (mul_mem hτ (hι.supportedAut_mono hΓ (hβ.mem_supportedAut g))) (inv_mem hτ)

/-- On a half of the inner cone the transported action is its inner part. -/
theorem conj_apply_eq {P : Set V} {τS : A ≃⋆ₐ[ℂ] A} {βS : G → A ≃⋆ₐ[ℂ] A}
    (hτ : τS ∈ hι.supportedAut P) (heq : ∀ a ∈ hι.regionAlgebra P, τ a = τS a)
    (hβ : hι.IsOnSiteAction U B.U βU) (hβS : hι.IsOnSiteAction U (B.U ∩ P) βS) (g : G) {a : A}
    (ha : a ∈ hι.regionAlgebra P) : (τ * βU g * τ⁻¹) a = innerPart τS βS g a := by
  have h1 : τ.symm a = τS.symm a := by
    rw [← τ.symm_apply_apply (τS.symm a), heq _ (hτ.2 a ha).2, StarAlgEquiv.apply_symm_apply]
  show τ (βU g (τ.symm a)) = τS (βS g (τS.symm a))
  rw [h1, hβ.apply_eq_of_inter hβS (by rw [Set.inter_assoc, Set.inter_self]) g (hτ.2 a ha).2]
  exact heq _ ((hβS.mem_regionPreserving g) P _ (hτ.2 a ha).2).1

section

variable (hs : IsSplitting hι B σ τ τL τR) (hU : hι.IsOnSiteAction U B.U βU)
  (hL : hι.IsOnSiteAction U (B.U ∩ B.CL) βL) (hR : hι.IsOnSiteAction U (B.U ∩ B.CR) βR)

include hs hU hL hR

/-- The outer part is supported outside the inner cone in the upper set. -/
theorem outerPart_mem (g : G) : outerPart τ τL τR βU βL βR g ∈ hι.supportedAut B.outer := by
  have hLm : innerPart τL βL g ∈ hι.supportedAut B.CL :=
    innerPart_mem hs.τL_mem hL Set.inter_subset_right g
  have hRm : innerPart τR βR g ∈ hι.supportedAut B.CR :=
    innerPart_mem hs.τR_mem hR Set.inter_subset_right g
  have hc := (hι.commute_of_supportedAut hLm hRm B.disjoint_CL_CR)
  refine ⟨fun a ha => ?_, mul_mem (inv_mem (mul_mem
    (hι.mem_blockPreserving_of_disjoint hLm B.disjoint_CL_outer)
    (hι.mem_blockPreserving_of_disjoint hRm B.disjoint_CR_outer))) (mul_mem (mul_mem hs.τ_outer
    (hι.mem_blockPreserving_of_regionPreserving (hU.mem_regionPreserving g) _))
    (inv_mem hs.τ_outer))⟩
  have hset : B.outerᶜ = B.CL ∪ (B.CR ∪ B.Uᶜ \ (B.CL ∪ B.CR)) := by
    ext x
    simp only [outer, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union]
    tauto
  rw [hset] at ha
  refine hι.apply_eq_union (outerPart τ τL τR βU βL βR g : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A)
    (fun b hb => ?_) (fun b hb => hι.apply_eq_union
      (outerPart τ τL τR βU βL βR g : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A) (fun c hc' => ?_)
      (fun c hc' => ?_) hb) ha
  · show (innerPart τL βL g * innerPart τR βR g)⁻¹ ((τ * βU g * τ⁻¹) b) = b
    rw [conj_apply_eq hs.τL_mem hs.τL_eq hU hL g hb, hc.eq, mul_inv_rev, StarAlgEquiv.mul_apply,
      hι.apply_eq_self_of_disjoint (inv_mem hRm) B.disjoint_CL_CR.symm (hLm.2 b hb).1]
    exact StarAlgEquiv.symm_apply_apply _ _
  · show (innerPart τL βL g * innerPart τR βR g)⁻¹ ((τ * βU g * τ⁻¹) c) = c
    rw [conj_apply_eq hs.τR_mem hs.τR_eq hU hR g hc', mul_inv_rev, StarAlgEquiv.mul_apply,
      hι.apply_eq_self_of_disjoint (inv_mem hLm) B.disjoint_CL_CR (hRm.2 c hc').1]
    exact StarAlgEquiv.symm_apply_apply _ _
  · show (innerPart τL βL g * innerPart τR βR g)⁻¹ (τ (βU g (τ.symm c))) = c
    rw [hU.apply_eq_self (Set.disjoint_left.2 fun _ hx hx' => hx'.1 hx) g (hs.τ_lower c hc').2,
      StarAlgEquiv.apply_symm_apply]
    refine hι.apply_eq_self_of_disjoint (inv_mem (mul_mem
      (hι.supportedAut_mono Set.subset_union_left hLm)
      (hι.supportedAut_mono Set.subset_union_right hRm))) Set.disjoint_sdiff_right hc'

/-- The outer part differs from the whole transported action by an automorphism that fixes the
outer region and preserves the halves of the inner cone. -/
theorem correction_mem (hβ : hι.IsOnSiteAction U Set.univ β) (g : G) :
    (τ * β g * τ⁻¹)⁻¹ * outerPart τ τL τR βU βL βR g ∈ hι.blockPreserving B.CL ∧
    (τ * β g * τ⁻¹)⁻¹ * outerPart τ τL τR βU βL βR g ∈ hι.blockPreserving B.CR ∧
    ∀ a ∈ hι.regionAlgebra B.outer,
      ((τ * β g * τ⁻¹)⁻¹ * outerPart τ τL τR βU βL βR g) a = a := by
  have ho := outerPart_mem hs hU hL hR g
  have hb := fun P => hι.mem_blockPreserving_of_regionPreserving (hβ.mem_regionPreserving g) P
  refine ⟨mul_mem (inv_mem (mul_mem (mul_mem hs.τ_CL (hb _)) (inv_mem hs.τ_CL)))
      (hι.mem_blockPreserving_of_disjoint ho B.disjoint_CL_outer.symm),
    mul_mem (inv_mem (mul_mem (mul_mem hs.τ_CR (hb _)) (inv_mem hs.τ_CR)))
      (hι.mem_blockPreserving_of_disjoint ho B.disjoint_CR_outer.symm), fun a ha => ?_⟩
  have h1 : (τ * βU g * τ⁻¹) a ∈ hι.regionAlgebra B.outer :=
    ((mul_mem (mul_mem hs.τ_outer (hι.mem_blockPreserving_of_regionPreserving
      (hU.mem_regionPreserving g) _)) (inv_mem hs.τ_outer)) a ha).1
  have h2 : outerPart τ τL τR βU βL βR g a = (τ * βU g * τ⁻¹) a :=
    hι.apply_eq_self_of_disjoint (inv_mem (mul_mem
      (hι.supportedAut_mono Set.subset_union_left
        (innerPart_mem hs.τL_mem hL Set.inter_subset_right g))
      (hι.supportedAut_mono Set.subset_union_right
        (innerPart_mem hs.τR_mem hR Set.inter_subset_right g)))) Set.disjoint_sdiff_right h1
  have h3 : (τ * βU g * τ⁻¹) a = (τ * β g * τ⁻¹) a := by
    show τ (βU g (τ.symm a)) = τ (β g (τ.symm a))
    rw [hU.apply_eq_of_inter hβ (by
      rw [Set.univ_inter, Set.inter_eq_right]
      exact Set.sdiff_subset) g (hs.τ_outer a ha).2]
  rw [StarAlgEquiv.mul_apply, h2, h3]
  exact StarAlgEquiv.symm_apply_apply _ _

/-- **The vector.** If the transported action is implemented in `π₀ ∘ σ`, the outer part gives
a representation with a vector that is a product over the strips and the top, and is the given
vector on the top. -/
theorem exists_product_vector (hβ : hι.IsOnSiteAction U Set.univ β)
    (hprod : ∀ Γ : Set V, ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ,
      ⟪Ω, π₀ (a * b) Ω⟫_ℂ = ⟪Ω, π₀ a Ω⟫_ℂ * ⟪Ω, π₀ b Ω⟫_ℂ)
    (hΩ : ‖Ω‖ = 1) (g : G) {u : unitary (H →L[ℂ] H)}
    (hu : (π₀.comp (σ : A →⋆ₐ[ℂ] A)).IsImplementer (τ * β g * τ⁻¹) u) :
    ∃ v : H, ‖v‖ = 1 ∧ ∀ a ∈ hι.regionAlgebra (B.T ∩ B.L), ∀ b ∈ hι.regionAlgebra (B.T ∩ B.R),
      ∀ c ∈ hι.regionAlgebra B.top,
        let w := fun x => ⟪v, π₀ (σ (outerPart τ τL τR βU βL βR g x)) v⟫_ℂ
        w (a * b * c) = w a * w b * w c ∧ w c = ⟪Ω, π₀ (σ c) Ω⟫_ℂ := by
  set o := outerPart τ τL τR βU βL βR g
  set k := (τ * β g * τ⁻¹)⁻¹ * o
  obtain ⟨hkL, hkR, hk⟩ := correction_mem hs hU hL hR hβ g
  have hw : ∀ x, ⟪(u : H →L[ℂ] H) Ω, π₀ (σ (o x)) ((u : H →L[ℂ] H) Ω)⟫_ℂ =
      ⟪Ω, π₀ (σ (k x)) Ω⟫_ℂ := fun x => by
    have h := hu (k x)
    change π₀ (σ (((τ * β g * τ⁻¹) * k) x)) = _ at h
    rw [show (τ * β g * τ⁻¹) * k = o from mul_inv_cancel_left _ _] at h
    rw [h, mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
      Unitary.star_mul_self_of_mem u.2]
    rfl
  have htop : B.top ⊆ B.outer := fun x hx =>
    ⟨B.T_subset hx.1, fun h => hx.2 (h.imp (fun h => B.CL_subset h) fun h => B.CR_subset h)⟩
  have mem : ∀ {S C : Set V}, C ⊆ S → σ ∈ hι.blockPreserving S →
      k ∈ hι.blockPreserving C → B.T ∩ S ⊆ C ∪ B.outer →
      ∀ a ∈ hι.regionAlgebra (B.T ∩ S), σ (k a) ∈ hι.regionAlgebra S := by
    intro S C hCS hσ hkC hsub a ha
    refine (hσ _ ?_).1
    rw [show B.T ∩ S = (B.T ∩ S ∩ C) ∪ (B.T ∩ S) \ C from (Set.inter_union_sdiff _ _).symm] at ha
    refine hι.apply_mem_union (k : A →⋆ₐ[ℂ] A) (fun b hb => hι.regionAlgebra_mono hCS
      (hkC b (hι.regionAlgebra_mono Set.inter_subset_right hb)).1) (fun b hb => ?_) ha
    show k b ∈ _
    rw [hk b (hι.regionAlgebra_mono
      (fun x hx => (hsub hx.1).resolve_left hx.2) hb)]
    exact hι.regionAlgebra_mono (fun x hx => hx.1.2) hb
  have hsubL : B.T ∩ B.L ⊆ B.CL ∪ B.outer := fun x hx => by
    by_cases h : x ∈ B.CL
    · exact Or.inl h
    · exact Or.inr ⟨B.T_subset hx.1, fun h' => h'.elim h fun h'' =>
        Set.disjoint_left.1 B.disjoint hx.2 (B.CR_subset h'')⟩
  have hsubR : B.T ∩ B.R ⊆ B.CR ∪ B.outer := fun x hx => by
    by_cases h : x ∈ B.CR
    · exact Or.inl h
    · exact Or.inr ⟨B.T_subset hx.1, fun h' => h'.elim
        (fun h'' => Set.disjoint_left.1 B.disjoint (B.CL_subset h'') hx.2) h⟩
  refine ⟨(u : H →L[ℂ] H) Ω, by rw [Unitary.norm_map, hΩ], fun a ha b hb c hc => ?_⟩
  have hka := mem B.CL_subset hs.σ_L hkL hsubL a ha
  have hkb := mem B.CR_subset hs.σ_R hkR hsubR b hb
  have hkc : σ (k c) ∈ hι.regionAlgebra B.top := by
    rw [hk c (hι.regionAlgebra_mono htop hc)]
    exact (hs.σ_top c hc).1
  dsimp only
  simp only [hw]
  refine ⟨?_, by rw [hk c (hι.regionAlgebra_mono htop hc)]⟩
  simp only [map_mul k, map_mul σ]
  rw [hprod (B.L ∪ B.R) _
      (mul_mem (hι.regionAlgebra_mono Set.subset_union_left hka)
        (hι.regionAlgebra_mono Set.subset_union_right hkb)) _
      (hι.regionAlgebra_mono (fun x hx => hx.2) hkc),
    hprod B.L _ hka _ (hι.regionAlgebra_mono B.disjoint.symm.subset_compl_right hkb)]

/-- **Automorphisms of the strips that reproduce the outer part give cone data.** -/
theorem exists_coneData {θL θR : A ≃⋆ₐ[ℂ] A} (hθL : θL ∈ hι.supportedAut (B.T ∩ B.L))
    (hθR : θR ∈ hι.supportedAut (B.T ∩ B.R)) (g : G) {y : unitary (H →L[ℂ] H)}
    (hy : (π₀.comp (σ : A →⋆ₐ[ℂ] A)).IsImplementer
      (outerPart τ τL τR βU βL βR g * (θL * θR)⁻¹) y) :
    ∃ ηL ∈ hι.supportedAut B.KL, ∃ ηR ∈ hι.supportedAut B.KR,
      ((π₀.comp (σ : A →⋆ₐ[ℂ] A)).comp (τ : A →⋆ₐ[ℂ] A)).IsImplementer
        (βU g * (ηL * ηR)⁻¹) y := by
  have hLm : innerPart τL βL g ∈ hι.supportedAut B.CL :=
    innerPart_mem hs.τL_mem hL Set.inter_subset_right g
  have hRm : innerPart τR βR g ∈ hι.supportedAut B.CR :=
    innerPart_mem hs.τR_mem hR Set.inter_subset_right g
  have hconj : ∀ {S : Set V} {f : A ≃⋆ₐ[ℂ] A}, τ ∈ hι.blockPreserving S →
      τ ∈ hι.blockPreserving Sᶜ → f ∈ hι.supportedAut S → τ⁻¹ * f * τ ∈ hι.supportedAut S :=
    fun {S f} hS hS' hf => ⟨fun a ha => by
      show τ.symm (f (τ a)) = a
      rw [hf.1 _ (hS' a ha).1, StarAlgEquiv.symm_apply_apply],
      (mul_mem (mul_mem (inv_mem hS) hf.2) hS : τ⁻¹ * f * τ ∈ hι.blockPreserving S)⟩
  refine ⟨τ⁻¹ * (θL * innerPart τL βL g) * τ, hconj hs.τ_KL.1 hs.τ_KL.2
      (mul_mem (hι.supportedAut_mono B.stripL_subset hθL) (hι.supportedAut_mono B.CL_subset_K hLm)),
    τ⁻¹ * (θR * innerPart τR βR g) * τ, hconj hs.τ_KR.1 hs.τ_KR.2
      (mul_mem (hι.supportedAut_mono B.stripR_subset hθR) (hι.supportedAut_mono B.CR_subset_K hRm)),
    ?_⟩
  have ho := hι.commute_of_supportedAut
    (mul_mem (hι.supportedAut_mono Set.subset_union_left hLm)
      (hι.supportedAut_mono Set.subset_union_right hRm) :
      innerPart τL βL g * innerPart τR βR g ∈ hι.supportedAut (B.CL ∪ B.CR))
    (outerPart_mem hs hU hL hR g) Set.disjoint_sdiff_right
  have hc : Commute θR (innerPart τL βL g) :=
    hι.commute_of_supportedAut hθR hLm
      (B.disjoint.symm.mono Set.inter_subset_right B.CL_subset)
  have key := hy.comp (τ := τ)
  have e : τ⁻¹ * (outerPart τ τL τR βU βL βR g * (θL * θR)⁻¹) * τ =
      βU g * (τ⁻¹ * (θL * innerPart τL βL g) * τ * (τ⁻¹ * (θR * innerPart τR βR g) * τ))⁻¹ := by
    calc _ = τ⁻¹ * ((innerPart τL βL g * innerPart τR βR g) * outerPart τ τL τR βU βL βR g *
          (innerPart τL βL g * innerPart τR βR g)⁻¹ * (θL * θR)⁻¹) * τ := by
            rw [ho.eq, mul_inv_cancel_right]
      _ = βU g * (τ⁻¹ * (θL * (θR * innerPart τL βL g) * innerPart τR βR g) * τ)⁻¹ := by
            simp only [outerPart]; group
      _ = _ := by rw [hc.eq]; group
  rwa [e] at key

end

end ConeBlocks

end Quantum.Lattice
