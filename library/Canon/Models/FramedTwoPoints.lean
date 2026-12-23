import Canon.CategoryTheory.Bicategory.AdjointSubcategory

open Set Topology Manifold
open scoped ContDiff

noncomputable section

namespace FramedTwoPoints

local notation "K₁" => EuclideanSpace ℝ (Fin (1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))))

/-- The carrier `pt ⊔ pt`: two copies of the point `ℝ⁰`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
abbrev Carrier : Type := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)

/-- `pt ⊔ pt` is discrete (a finite T1 space).
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
instance instDiscreteTopologyCarrier : DiscreteTopology Carrier := Finite.instDiscreteTopology

local notation "Fib₀" => K₁ × EuclideanSpace ℝ (Fin 0)
local notation "Tot₀" => Bundle.TotalSpace Fib₀
  (Bundle.Trivial Carrier K₁ ×ᵇ TangentSpace (𝓡 0) (M := Carrier))

/-- The identity trivialization `⟨b, (a, v)⟩ ↦ (b, (a, v))` of `(1) ⊕ T(pt ⊔ pt)`, a
homeomorphism.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def homeomorph : Tot₀ ≃ₜ Carrier × Fib₀ where
  toFun p := (p.proj, ((show K₁ from p.2.1), p.2.2))
  invFun q := ⟨q.1, (q.2.1, q.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have hd := (FiberBundle.Prod.isInducing_diag K₁ (Bundle.Trivial Carrier K₁)
      (EuclideanSpace ℝ (Fin 0)) (TangentSpace (𝓡 0))).continuous
    have h₁ : Continuous fun p : Tot₀ => (⟨p.1, p.2.1⟩ : Bundle.TotalSpace K₁
        (Bundle.Trivial Carrier K₁)) := continuous_fst.comp hd
    have h₀ := (Bundle.Trivial.homeomorphProd _ _).continuous.comp h₁
    have hb : Continuous fun p : Tot₀ => p.proj := continuous_fst.comp h₀
    refine hb.prodMk (Continuous.prodMk ?_ ?_)
    · exact continuous_snd.comp h₀
    · exact (continuous_const (y := (0 : EuclideanSpace ℝ (Fin 0)))).congr fun _ =>
        Subsingleton.elim _ _
  continuous_invFun := by
    refine (FiberBundle.Prod.isInducing_diag K₁ (Bundle.Trivial Carrier K₁)
      (EuclideanSpace ℝ (Fin 0)) (TangentSpace (𝓡 0))).continuous_iff.2
      (Continuous.prodMk ?_ ?_)
    · exact (Bundle.Trivial.homeomorphProd _ _).symm.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    · exact ((continuous_of_discreteTopology (f := fun b : Carrier =>
        (⟨b, 0⟩ : TangentBundle (𝓡 0) Carrier))).comp continuous_fst).congr fun q =>
          congrArg (fun v : EuclideanSpace ℝ (Fin 0) => (⟨q.1, v⟩ : TangentBundle (𝓡 0) Carrier))
            (Subsingleton.elim _ _)

/-- The `1`-framing of `pt ⊔ pt`: `+1 ∈ ℝ ≃ ℝ ⊕ T_pt` at both points.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def framing : DFraming (𝓡 0) Carrier 1 where
  finrank_le := by simp only [finrank_euclideanSpace, Fintype.card_eq_zero, zero_le]
  toFraming := Bundle.Framing.ofHomeomorph homeomorph (fun _ => rfl) fun _ =>
    { map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }

/-- `pt₊ ⊔ pt₊`, an object of `Bord^fr⟨0, 1⟩`: two points, the `(1)`-summand framed by `+1` at
both.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def twoPoints : ClosedFramedManifold.{0} 0 where
  carrier := Carrier
  framing := framing

/-- The first point of `pt₊ ⊔ pt₊`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def first : twoPoints.carrier := Sum.inl 0

/-- The second point of `pt₊ ⊔ pt₊`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
def second : twoPoints.carrier := Sum.inr 0

/-- The carrier of `pt₊ ⊔ pt₊` is discrete.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
instance instDiscreteTopologyTwoPoints : DiscreteTopology twoPoints.carrier :=
  instDiscreteTopologyCarrier

/-- The two points of `pt₊ ⊔ pt₊` are distinct.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
-/
theorem first_ne_second : first ≠ second := Sum.inl_ne_inr

end FramedTwoPoints
