/-
The matrix of a connection on a torsor at a point.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionDerivation
import Canon.Lemmas.SatakeTheory.Parabolic.Attractor

/-!
# Connections on a torsor at a point

Let `T` be the functions on a torsor with a derivation `δ` and let `x` be a point of the torsor
with values in an algebra `B` with a derivation `D`.  Displacing the point along `δ` and displacing
its values along `D` gives two points over the dual numbers of `B`.  If the image of `x` in the base
is horizontal they differ by one element of the group, which is `1 + ε A` for the matrix `A` of the
connection at `x`.  Translating `x` changes it by the gauge transformation.

## Main definitions

* `MainEquivalence.IsConnectionAt`: the element of a connection at a point.

## Main results

* `MainEquivalence.existsUnique_isConnectionAt`
* `MainEquivalence.IsConnectionAt.act`: gauge transformations.
-/

noncomputable section

open Coalgebra HopfAlgebra RightComodule TrivSqZeroExt WithConv
open scoped TensorProduct

namespace MainEquivalence

section Flow

variable {k B C : Type*} [CommRing k] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

/-- The map `b ↦ b + ε D b` of a derivation. -/
def flow (D : Derivation k B B) : B →ₐ[k] DualNumber B :=
  D.exists_algHom_dualNumber.choose

theorem flow_apply (D : Derivation k B B) (b : B) : flow D b = inl b + inr (D b) :=
  D.exists_algHom_dualNumber.choose_spec b

@[simp]
theorem fst_flow (D : Derivation k B B) (b : B) : fst (flow D b) = b := by
  simp [flow_apply]

@[simp]
theorem snd_flow (D : Derivation k B B) (b : B) : snd (flow D b) = D b := by
  simp [flow_apply, -DualNumber.inr_eq_smul_eps]

end Flow

variable {k H T T' B B' S : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing T]
  [Algebra k T] [CommRing T'] [Algebra k T'] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  {ρ : RightComodule k H T} (hρ : ρ.IsAlgebraCoaction) {ρ' : RightComodule k H T'}
  {hρ' : ρ'.IsAlgebraCoaction} (δ : Derivation k T T) {δ' : Derivation k T' T'}
  (D : Derivation k B B) {D' : Derivation k B' B'}

/-- The displacement `t ↦ x t + ε x (δ t)` of a point along a derivation. -/
def displace (x : T →ₐ[k] B) : T →ₐ[k] DualNumber B :=
  (DualNumber.mapAlgHom x 1).comp (flow δ)

@[simp]
theorem fst_displace (x : T →ₐ[k] B) (t : T) : fst (displace δ x t) = x t := by
  simp [displace]

@[simp]
theorem snd_displace (x : T →ₐ[k] B) (t : T) : snd (displace δ x t) = x (δ t) := by
  simp [displace]

/-- The element `c` of the group of dual numbers carries the displacement of the point `x` by the
derivation of its values to the displacement by the derivation of the torsor: it is `1 + ε A` for
the matrix `A` of the connection at `x`. -/
def IsConnectionAt (x : T →ₐ[k] B) (c : Points k H (DualNumber B)) : Prop :=
  hρ.act ((flow D).comp x) (c : WithConv (H →ₐ[k] DualNumber B)) = displace δ x

variable {δ D hρ}

/-- A point of a torsor whose image in the base is horizontal has a connection element. -/
theorem existsUnique_isConnectionAt [CommRing S] [Algebra k S] [Algebra S T] [IsScalarTower k S T]
    (h : hρ.IsTorsor S) {x : T →ₐ[k] B}
    (hx : ∀ s, D (x (algebraMap S T s)) = x (δ (algebraMap S T s))) :
    ∃! c : Points k H (DualNumber B), IsConnectionAt hρ δ D x c := by
  have h1 : ∀ s, (flow D).comp x (algebraMap S T s) = displace δ x (algebraMap S T s) :=
    fun s => by ext <;> simp [hx]
  obtain ⟨c, hc, hcu⟩ := h.existsUnique_act_eq ((flow D).comp x) (displace δ x) h1
  obtain ⟨c', hc', -⟩ := h.existsUnique_act_eq (displace δ x) ((flow D).comp x) fun s => (h1 s).symm
  have e1 : c * c' = 1 := (h.existsUnique_act_eq ((flow D).comp x) ((flow D).comp x)
    fun _ => rfl).unique (by rw [← hρ.act_act, hc, hc']) (hρ.act_one _)
  have e2 : c' * c = 1 := (h.existsUnique_act_eq (displace δ x) (displace δ x)
    fun _ => rfl).unique (by rw [← hρ.act_act, hc', hc]) (hρ.act_one _)
  exact ⟨⟨c, c', e1, e2⟩, hc, fun d hd => Units.ext (hcu _ hd)⟩

/-- Maps of the values. -/
theorem IsConnectionAt.comp_left {x : T →ₐ[k] B} {c : Points k H (DualNumber B)}
    (hc : IsConnectionAt hρ δ D x c) (φ : B →ₐ[k] B') (hφ : ∀ b, D' (φ b) = φ (D b)) :
    IsConnectionAt hρ δ D' (φ.comp x) (pointsMap k H (DualNumber.mapAlgHom φ 1) c) := by
  have h1 : (flow D').comp (φ.comp x) = (DualNumber.mapAlgHom φ 1).comp ((flow D).comp x) :=
    AlgHom.ext fun t => by ext <;> simp [hφ]
  have h2 : displace δ (φ.comp x) = (DualNumber.mapAlgHom φ 1).comp (displace δ x) :=
    AlgHom.ext fun t => by ext <;> simp
  rw [IsConnectionAt, h1, h2, ← hc, hρ.comp_act]
  rfl

/-- Maps of torsors. -/
theorem IsConnectionAt.comp_right {x : T →ₐ[k] B} {c : Points k H (DualNumber B)}
    (hc : IsConnectionAt hρ δ D x c) {f : T' →ₐ[k] T} (hf : ρ'.IsEquivariant ρ f.toLinearMap)
    (hδ : ∀ t, f (δ' t) = δ (f t)) : IsConnectionAt hρ' δ' D (x.comp f) c := by
  rw [IsConnectionAt, ← AlgHom.comp_assoc, ← hρ'.act_comp_of_isEquivariant hρ hf, hc]
  refine AlgHom.ext fun t => ?_
  ext <;> simp [hδ]

/-- The displacement of a translate. -/
theorem displace_act (hδ : ρ.IsEquivariant ρ δ.toLinearMap) (x : T →ₐ[k] B)
    (g : WithConv (H →ₐ[k] B)) : displace δ (hρ.act x g) =
      hρ.act (displace δ x) (toConv ((TrivSqZeroExt.inlAlgHom k B B).comp g.ofConv)) := by
  have key : ∀ z : T ⊗[k] H, Algebra.TensorProduct.lift (displace δ x)
      ((TrivSqZeroExt.inlAlgHom k B B).comp g.ofConv) (fun _ _ => Commute.all _ _) z =
      inl (Algebra.TensorProduct.lift x g.ofConv (fun _ _ => Commute.all _ _) z) +
        inr (Algebra.TensorProduct.lift x g.ofConv (fun _ _ => Commute.all _ _)
          (δ.toLinearMap.rTensor H z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, inl_add, inr_add]; abel
    | tmul a b => ext <;> simp [TrivSqZeroExt.inlAlgHom, -DualNumber.inr_eq_smul_eps, mul_comm]
  refine AlgHom.ext fun t => ?_
  refine Eq.trans ?_ (key (ρ.coact t)).symm
  rw [hδ.apply]
  ext <;> simp [hρ.act_apply, -DualNumber.inr_eq_smul_eps]

/-- Translations: the change of the connection by a gauge transformation. -/
theorem IsConnectionAt.act {x : T →ₐ[k] B} {c : Points k H (DualNumber B)}
    (hc : IsConnectionAt hρ δ D x c) (hδ : ρ.IsEquivariant ρ δ.toLinearMap) (g : Points k H B) :
    IsConnectionAt hρ δ D (hρ.act x (g : WithConv (H →ₐ[k] B)))
      ((pointsMap k H (flow D) g)⁻¹ * c * pointsMap k H (TrivSqZeroExt.inlAlgHom k B B) g) := by
  have h1 : toConv ((flow D).comp (g : WithConv (H →ₐ[k] B)).ofConv) =
      ((pointsMap k H (flow D) g : Points k H (DualNumber B)) : WithConv _) := rfl
  have h2 : toConv ((TrivSqZeroExt.inlAlgHom k B B).comp (g : WithConv (H →ₐ[k] B)).ofConv) =
      ((pointsMap k H (TrivSqZeroExt.inlAlgHom k B B) g : Points k H (DualNumber B)) :
        WithConv _) := rfl
  rw [IsConnectionAt, hρ.comp_act, displace_act hδ, ← hc, h1, h2, hρ.act_act, hρ.act_act,
    ← Units.val_mul, ← Units.val_mul, mul_assoc, mul_inv_cancel_left]

end MainEquivalence
