/-
The copies of the manifold in the colour cover.
-/
import Canon.Lemmas.Manifold3.ColourCover.Cover
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# The copies of the manifold in the colour cover

Each choice of signs gives a copy of the manifold in the colour cover, which the folding map
retracts, so it is injective on fundamental groups.  Reversing signs permutes the copies.

## Main definitions

* `Manifold3.ColourPattern.copy`: a copy;
* `Manifold3.ColourPattern.flip`: reversing signs.

## Main results

* `Manifold3.ColourPattern.isEmbedding_copy`, `Manifold3.ColourPattern.injective_map_copy`.
-/

noncomputable section

open Set Topology TopManifold

namespace Manifold3.ColourPattern

variable {N : Type} [TopologicalSpace N] (P : ColourPattern N)

/-- The copy of the manifold with given signs. -/
def copy (c : Bool → Bool) : C(N, P.Cover) :=
  ⟨fun x => Cover.mk P x c, P.continuous_mk.comp (continuous_id.prodMk continuous_const)⟩

/-- A point of a copy. -/
@[simp] theorem copy_apply (c : Bool → Bool) (x : N) : P.copy c x = Cover.mk P x c := rfl

/-- A copy is embedded. -/
theorem isEmbedding_copy (c : Bool → Bool) : IsEmbedding (P.copy c) :=
  Function.LeftInverse.isEmbedding (f := P.base) (fun _ => rfl) P.continuous_base
    (P.copy c).continuous

/-- A copy is injective on fundamental groups. -/
theorem injective_map_copy (c : Bool → Bool) (x : N) :
    Function.Injective (FundamentalGroup.map (P.copy c) x) :=
  FundamentalGroup.map_injective_of_comp_eq_id _ ⟨P.base, P.continuous_base⟩ rfl x

/-- Reversing the signs given by `ε`, as a map. -/
def flipMap (ε : Bool → Bool) : C(P.Cover, P.Cover) :=
  ⟨Quotient.lift (fun q : N × (Bool → Bool) => Cover.mk P q.1 fun b => q.2 b ^^ ε b)
    fun (q r : N × (Bool → Bool)) (h : q.1 = r.1 ∧ ∀ b, q.1 ∉ P.colourSet b → q.2 b = r.2 b) =>
      P.mk_eq_mk_iff.2 ⟨h.1, fun b hb => congrArg (· ^^ ε b) (h.2 b hb)⟩,
    (P.continuous_mk.comp (continuous_fst.prodMk (continuous_of_discreteTopology
      (f := fun c : Bool → Bool => fun b => c b ^^ ε b) |>.comp continuous_snd))).quotient_lift _⟩

/-- Reversing signs twice changes nothing. -/
theorem flipMap_flipMap (ε : Bool → Bool) (q : P.Cover) : P.flipMap ε (P.flipMap ε q) = q := by
  obtain ⟨x, c, rfl⟩ := P.exists_mk q
  show Cover.mk P x (fun b => (c b ^^ ε b) ^^ ε b) = Cover.mk P x c
  congr 1
  funext b
  cases c b <;> cases ε b <;> rfl

/-- Reversing the signs given by `ε`. -/
def flip (ε : Bool → Bool) : P.Cover ≃ₜ P.Cover where
  toFun := P.flipMap ε
  invFun := P.flipMap ε
  left_inv := P.flipMap_flipMap ε
  right_inv := P.flipMap_flipMap ε
  continuous_toFun := (P.flipMap ε).continuous
  continuous_invFun := (P.flipMap ε).continuous

/-- Reversing signs on a copy. -/
theorem flip_mk (ε : Bool → Bool) (x : N) (c : Bool → Bool) :
    P.flip ε (Cover.mk P x c) = Cover.mk P x fun b => c b ^^ ε b := rfl

/-- Reversing signs keeps the point below. -/
theorem base_flip (ε : Bool → Bool) (q : P.Cover) : P.base (P.flip ε q) = P.base q := by
  obtain ⟨x, c, rfl⟩ := P.exists_mk q
  rfl

/-- Reversing signs carries the copy without signs to any copy. -/
theorem flip_comp_copy (c : Bool → Bool) :
    (P.flip c : C(P.Cover, P.Cover)).comp (P.copy fun _ => false) = P.copy c :=
  ContinuousMap.ext fun x => (P.flip_mk c x fun _ => false).trans
    (congrArg (Cover.mk P x) (funext fun b => Bool.false_xor (c b)))

end Manifold3.ColourPattern

end
