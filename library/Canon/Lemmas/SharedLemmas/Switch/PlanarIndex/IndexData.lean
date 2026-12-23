/-
The 3-cocycle of cone automorphisms implementing a half-plane symmetry.
-/
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.SplitFrame
import Canon.Lemmas.Quantum.Lattice.TwoDim.Cocycle

/-!
# The cocycle of cone data

Let `π` be an irreducible representation in which implemented products of automorphisms supported
in two sets `L` and `R` of sites have implemented factors with commuting implementers, and let `β`
be an action preserving all regions whose elements are implemented up to products `ηL g * ηR g`.
Then the right hand twists of `ηR` are implemented, their implementers have an obstruction, which
is a 3-cocycle, and two choices of data give cohomologous cocycles.

## Main results

* `SharedLemmas.Quantum.Lattice.IsConeData.exists_implements_twist`: the twists are implemented.
* `SharedLemmas.Quantum.Lattice.IsConeData.existsUnique_obstruction`: the obstruction.
* `SharedLemmas.Quantum.Lattice.IsConeData.exists_coboundary`: two choices of data are cohomologous.
-/

open SharedLemmas Quantum.Lattice TwistedConjugation
open SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra

universe u v

namespace SharedLemmas.Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {G : Type*} [Group G] {L R : Set V}

/-- In `π` the implemented products of automorphisms supported in `L` and in `R` have implemented
factors with commuting implementers. -/
structure IsConeFrame (hι : IsQuasiLocalAlgebra d ι) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (L R : Set V) : Prop where
  /-- The two sets are disjoint. -/
  disjoint : Disjoint L R
  /-- The representation is irreducible. -/
  isIrreducibleRep : π.IsIrreducibleRep
  /-- The right factor is implemented. -/
  exists_implements : ∀ f ∈ hι.supportedAut L, ∀ g ∈ hι.supportedAut R,
    ∀ w : unitary (H →L[ℂ] H), hι.Implements Set.univ (fun _ : Unit => f * g)
        (π.comp (hι.regionAlgebra Set.univ).subtype) (fun _ => w) →
      ∃ u : unitary (H →L[ℂ] H), hι.Implements Set.univ (fun _ : Unit => g)
        (π.comp (hι.regionAlgebra Set.univ).subtype) fun _ => u
  /-- Implementers of the two sides commute. -/
  commute : ∀ f ∈ hι.supportedAut L, ∀ g ∈ hι.supportedAut R, ∀ u w : unitary (H →L[ℂ] H),
    hι.Implements Set.univ (fun _ : Unit => g)
      (π.comp (hι.regionAlgebra Set.univ).subtype) (fun _ => u) →
    hι.Implements Set.univ (fun _ : Unit => f)
      (π.comp (hι.regionAlgebra Set.univ).subtype) (fun _ => w) → Commute u w

/-- The twist of the family `η` by the action `β`. -/
def coneTwist (β : G →* (A ≃⋆ₐ[ℂ] A)) (η : G → A ≃⋆ₐ[ℂ] A) (g h : G) : A ≃⋆ₐ[ℂ] A :=
  η h * (β h)⁻¹ * η g * β h * (η (g * h))⁻¹

/-- Automorphisms in `L` and in `R` and unitaries that implement `β` up to their products. -/
structure IsConeData (hι : IsQuasiLocalAlgebra d ι) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (L R : Set V)
    (β : G →* (A ≃⋆ₐ[ℂ] A)) (ηL ηR : G → A ≃⋆ₐ[ℂ] A) (W : G → unitary (H →L[ℂ] H)) : Prop where
  /-- The left automorphisms are supported in `L`. -/
  left_mem : ∀ g, ηL g ∈ hι.supportedAut L
  /-- The right automorphisms are supported in `R`. -/
  right_mem : ∀ g, ηR g ∈ hι.supportedAut R
  /-- The action preserves all regions. -/
  preserving : ∀ g, β g ∈ hι.regionPreserving
  /-- The unitaries implement the action up to the products. -/
  implements : hι.Implements Set.univ (fun g => β g * (ηL g * ηR g)⁻¹)
    (π.comp (hι.regionAlgebra Set.univ).subtype) W

/-- The implementers of automorphisms supported in `R`. -/
def implementerSubgroup (hι : IsQuasiLocalAlgebra d ι) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (R : Set V) :
    Subgroup (unitary (H →L[ℂ] H)) where
  carrier := {x | ∃ f ∈ hι.supportedAut R, hι.Implements Set.univ (fun _ : Unit => f)
    (π.comp (hι.regionAlgebra Set.univ).subtype) fun _ => x}
  one_mem' := ⟨1, one_mem _, implements_one⟩
  mul_mem' := fun ⟨f, hf, hfx⟩ ⟨g, hg, hgy⟩ => ⟨f * g, mul_mem hf hg, hfx.mul hgy⟩
  inv_mem' := fun ⟨f, hf, hfx⟩ => ⟨f⁻¹, inv_mem hf, hfx.inv⟩

variable {β : G →* (A ≃⋆ₐ[ℂ] A)} {ηL ηR ηL' ηR' : G → A ≃⋆ₐ[ℂ] A}
  {W W' : G → unitary (H →L[ℂ] H)} {u u' : G → G → unitary (H →L[ℂ] H)}
  {c c' : G → G → G → Circle}

namespace IsConeData

variable (hF : IsConeFrame hι π L R) (hD : IsConeData hι π L R β ηL ηR W)

include hD in
theorem conj_mem {k : G} {S : Set V} {f : A ≃⋆ₐ[ℂ] A} (hf : f ∈ hι.supportedAut S) :
    (β k)⁻¹ * f * β k ∈ hι.supportedAut S := by
  simpa using hι.conj_mem_supportedAut (inv_mem (hD.preserving k)) hf

include hD in
theorem coneTwist_mem (g h : G) : coneTwist β ηR g h ∈ hι.supportedAut R := by
  have := mul_mem (mul_mem (hD.right_mem h) (hD.conj_mem (k := h) (hD.right_mem g)))
    (inv_mem (hD.right_mem (g * h)))
  simpa only [coneTwist, mul_assoc] using this

include hD in
theorem coneTwist_left_mem (g h : G) : coneTwist β ηL g h ∈ hι.supportedAut L := by
  have := mul_mem (mul_mem (hD.left_mem h) (hD.conj_mem (k := h) (hD.left_mem g)))
    (inv_mem (hD.left_mem (g * h)))
  simpa only [coneTwist, mul_assoc] using this

include hF hD in
/-- The product of the three unitaries implements both twists at once. -/
theorem implements_both (g h : G) :
    hι.Implements Set.univ (fun _ : Unit => coneTwist β ηL g h * coneTwist β ηR g h)
      (π.comp (hι.regionAlgebra Set.univ).subtype)
      fun _ => (W h)⁻¹ * (W g)⁻¹ * W (g * h) := by
  have key : hι.Implements Set.univ
      (fun _ : Unit => (β h * (ηL h * ηR h)⁻¹)⁻¹ * (β g * (ηL g * ηR g)⁻¹)⁻¹ *
        (β (g * h) * (ηL (g * h) * ηR (g * h))⁻¹))
      (π.comp (hι.regionAlgebra Set.univ).subtype) fun _ => (W h)⁻¹ * (W g)⁻¹ * W (g * h) :=
    ((hD.implements.single h).inv.mul (hD.implements.single g).inv).mul
      (hD.implements.single (g * h))
  have hb : ∀ k {a b : A ≃⋆ₐ[ℂ] A}, a ∈ hι.supportedAut L → b ∈ hι.supportedAut R →
      Commute ((β k)⁻¹ * a * β k) b := fun k a b ha hb' =>
    hι.commute_of_supportedAut (hD.conj_mem ha) hb' hF.disjoint
  have e : coneTwist β ηL g h * coneTwist β ηR g h =
      (β h * (ηL h * ηR h)⁻¹)⁻¹ * (β g * (ηL g * ηR g)⁻¹)⁻¹ *
        (β (g * h) * (ηL (g * h) * ηR (g * h))⁻¹) := by
    have c1 : Commute ((β h)⁻¹ * ηL g * β h) (ηR h) := hb h (hD.left_mem g) (hD.right_mem h)
    have c2 : Commute ((β h)⁻¹ * ηR g * β h * (ηR (g * h))⁻¹) (ηL (g * h))⁻¹ :=
      (hι.commute_of_supportedAut (inv_mem (hD.left_mem (g * h)))
        (mul_mem (hD.conj_mem (hD.right_mem g)) (inv_mem (hD.right_mem (g * h))))
        hF.disjoint).symm
    have c3 : Commute (ηL (g * h))⁻¹ (ηR h) :=
      hι.commute_of_supportedAut (inv_mem (hD.left_mem _)) (hD.right_mem h) hF.disjoint
    calc coneTwist β ηL g h * coneTwist β ηR g h
        = ηL h * ((β h)⁻¹ * ηL g * β h) * ((ηL (g * h))⁻¹ * ηR h) *
            ((β h)⁻¹ * ηR g * β h * (ηR (g * h))⁻¹) := by simp only [coneTwist]; group
      _ = ηL h * (((β h)⁻¹ * ηL g * β h) * ηR h) *
            ((ηL (g * h))⁻¹ * ((β h)⁻¹ * ηR g * β h * (ηR (g * h))⁻¹)) := by
          rw [c3.eq]; group
      _ = _ := by rw [c1.eq, ← c2.eq, map_mul]; group
  rwa [← e] at key

include hF hD in
/-- **The twists are implemented.** -/
theorem exists_implements_twist :
    ∃ u : G → G → unitary (H →L[ℂ] H), ∀ g, hι.Implements Set.univ (coneTwist β ηR g)
      (π.comp (hι.regionAlgebra Set.univ).subtype) (u g) := by
  choose u hu using fun g h => hF.exists_implements _ (hD.coneTwist_left_mem g h) _
    (hD.coneTwist_mem g h) _ (hD.implements_both hF g h)
  exact ⟨u, fun g h => hu g h ()⟩

include hF in
/-- Implementers of the left side fix those of the right side under conjugation. -/
theorem conj_eq_of_mem {f : A ≃⋆ₐ[ℂ] A} (hf : f ∈ hι.supportedAut L)
    {w x : unitary (H →L[ℂ] H)} (hw : hι.Implements Set.univ (fun _ : Unit => f)
      (π.comp (hι.regionAlgebra Set.univ).subtype) fun _ => w)
    (hx : x ∈ implementerSubgroup hι π R) :
    w * x * w⁻¹ = x := by
  obtain ⟨g, hg, hgx⟩ := hx
  rw [← (hF.commute f hf g hg x w hgx hw).eq, mul_inv_cancel_right]

include hF hD in
/-- Conjugation by the unitaries carries implementers on the right to such. -/
theorem conjBy_implements {k : G} {f : A ≃⋆ₐ[ℂ] A} (hf : f ∈ hι.supportedAut R)
    {x : unitary (H →L[ℂ] H)} (hx : hι.Implements Set.univ (fun _ : Unit => f)
      (π.comp (hι.regionAlgebra Set.univ).subtype) fun _ => x) :
    hι.Implements Set.univ (fun _ : Unit => ηR k * ((β k)⁻¹ * f * β k) * (ηR k)⁻¹)
      (π.comp (hι.regionAlgebra Set.univ).subtype) fun _ => conjBy (W k) x := by
  have key : hι.Implements Set.univ
      (fun _ : Unit => (β k * (ηL k * ηR k)⁻¹)⁻¹ * f * (β k * (ηL k * ηR k)⁻¹))
      (π.comp (hι.regionAlgebra Set.univ).subtype) fun _ => conjBy (W k) x :=
    ((hD.implements.single k).inv.mul hx).mul (hD.implements.single k)
  have hm := mul_mem (mul_mem (hD.right_mem k) (hD.conj_mem (k := k) hf))
    (inv_mem (hD.right_mem k))
  have hc := hι.commute_of_supportedAut (hD.left_mem k) hm hF.disjoint
  have e : (β k * (ηL k * ηR k)⁻¹)⁻¹ * f * (β k * (ηL k * ηR k)⁻¹) =
      ηR k * ((β k)⁻¹ * f * β k) * (ηR k)⁻¹ :=
    calc _ = ηL k * (ηR k * ((β k)⁻¹ * f * β k) * (ηR k)⁻¹) * (ηL k)⁻¹ := by group
      _ = _ := by rw [hc.eq, mul_inv_cancel_right]
  rwa [e] at key

include hF hD in
theorem isTwisting (hu : ∀ g, hι.Implements Set.univ (coneTwist β ηR g)
      (π.comp (hι.regionAlgebra Set.univ).subtype) (u g)) :
    IsTwisting (implementerSubgroup hι π R) W u := by
  refine ⟨fun g h => ⟨_, hD.coneTwist_mem g h, (hu g).single h⟩, fun k x ⟨f, hf, hx⟩ =>
    ⟨_, mul_mem (mul_mem (hD.right_mem k) (hD.conj_mem (k := k) hf)) (inv_mem (hD.right_mem k)),
      hD.conjBy_implements hF hf hx⟩, fun h k x ⟨f, hf, hx⟩ => ?_⟩
  have hw : hι.Implements Set.univ (fun _ : Unit => coneTwist β ηL h k)
      (π.comp (hι.regionAlgebra Set.univ).subtype)
      fun _ => (u h k)⁻¹ * ((W k)⁻¹ * (W h)⁻¹ * W (h * k)) := by
    have : hι.Implements Set.univ
        (fun _ : Unit => (coneTwist β ηR h k)⁻¹ * (coneTwist β ηL h k * coneTwist β ηR h k))
        (π.comp (hι.regionAlgebra Set.univ).subtype)
        fun _ => (u h k)⁻¹ * ((W k)⁻¹ * (W h)⁻¹ * W (h * k)) :=
      ((hu h).single k).inv.mul (hD.implements_both hF h k)
    rwa [(hι.commute_of_supportedAut (hD.coneTwist_left_mem h k) (hD.coneTwist_mem h k)
      hF.disjoint).eq, inv_mul_cancel_left] at this
  have hy : conjBy (W (h * k)) x ∈ implementerSubgroup hι π R :=
    ⟨_, mul_mem (mul_mem (hD.right_mem _) (hD.conj_mem (k := h * k) hf))
      (inv_mem (hD.right_mem _)), hD.conjBy_implements hF hf hx⟩
  conv_rhs => rw [← conj_eq_of_mem hF (hD.coneTwist_left_mem h k) hw hy]
  simp only [conjBy]
  group

include hF hD in
/-- **The obstruction exists, is unique and is a 3-cocycle.** -/
theorem existsUnique_obstruction (hu : ∀ g, hι.Implements Set.univ (coneTwist β ηR g)
      (π.comp (hι.regionAlgebra Set.univ).subtype) (u g)) :
    (∃! c, IsObstruction (Unitary.scalarHom H) W u c) ∧
    ∀ c, IsObstruction (Unitary.scalarHom H) W u c →
      ∀ g h k f, c (g * h) k f * c g h (k * f) = c g h k * c g (h * k) f * c h k f := by
  have := hF.isIrreducibleRep.1
  refine ⟨?_, fun c hc => (hD.isTwisting hF hu).mul_eq Unitary.scalarHom_injective
    Unitary.scalarHom_mem_center hc⟩
  have hex : ∀ g h k, ∃ z, conjBy (W k) (u g h) * u (g * h) k =
      Unitary.scalarHom H z * (u h k * u g (h * k)) := fun g h k => by
    have e : ηR k * ((β k)⁻¹ * coneTwist β ηR g h * β k) * (ηR k)⁻¹ * coneTwist β ηR (g * h) k =
        coneTwist β ηR h k * coneTwist β ηR g (h * k) := by
      simp only [coneTwist, map_mul, ← mul_assoc g h k]
      group
    have h2 : hι.Implements Set.univ
        (fun _ : Unit => ηR k * ((β k)⁻¹ * coneTwist β ηR g h * β k) * (ηR k)⁻¹ *
          coneTwist β ηR (g * h) k)
        (π.comp (hι.regionAlgebra Set.univ).subtype)
        fun _ => conjBy (W k) (u g h) * u (g * h) k :=
      (hD.conjBy_implements hF (hD.coneTwist_mem g h) ((hu g).single h)).mul ((hu (g * h)).single k)
    rw [e] at h2
    exact (((hu h).single k).mul ((hu g).single (h * k))).exists_eq_scalarHom_mul
      hF.isIrreducibleRep h2 ()
  choose c hc using hex
  exact ⟨c, hc, fun c' hc' => IsObstruction.unique Unitary.scalarHom_injective hc' hc⟩

include hF hD in
/-- **Two choices of data have cohomologous cocycles.** -/
theorem exists_coboundary (hD' : IsConeData hι π L R β ηL' ηR' W')
    (hu : ∀ g, hι.Implements Set.univ (coneTwist β ηR g)
      (π.comp (hι.regionAlgebra Set.univ).subtype) (u g))
    (hu' : ∀ g, hι.Implements Set.univ (coneTwist β ηR' g)
      (π.comp (hι.regionAlgebra Set.univ).subtype) (u' g))
    (hc : IsObstruction (Unitary.scalarHom H) W u c)
    (hc' : IsObstruction (Unitary.scalarHom H) W' u' c') :
    ∃ a : G → G → Circle, ∀ g h k,
      c' g h k = c g h k * (a g h * a (g * h) k) / (a h k * a g (h * k)) := by
  have := hF.isIrreducibleRep.1
  have hδL : ∀ g, ηL' g * (ηL g)⁻¹ ∈ hι.supportedAut L := fun g =>
    mul_mem (hD'.left_mem g) (inv_mem (hD.left_mem g))
  have hδR : ∀ g, ηR' g * (ηR g)⁻¹ ∈ hι.supportedAut R := fun g =>
    mul_mem (hD'.right_mem g) (inv_mem (hD.right_mem g))
  have hboth : ∀ g, hι.Implements Set.univ
      (fun _ : Unit => ηL' g * (ηL g)⁻¹ * (ηR' g * (ηR g)⁻¹))
      (π.comp (hι.regionAlgebra Set.univ).subtype) fun _ => (W' g)⁻¹ * W g := fun g => by
    have key : hι.Implements Set.univ
        (fun _ : Unit => (β g * (ηL' g * ηR' g)⁻¹)⁻¹ * (β g * (ηL g * ηR g)⁻¹))
        (π.comp (hι.regionAlgebra Set.univ).subtype) fun _ => (W' g)⁻¹ * W g :=
      (hD'.implements.single g).inv.mul (hD.implements.single g)
    have c1 : Commute (ηL g)⁻¹ (ηR' g * (ηR g)⁻¹) :=
      hι.commute_of_supportedAut (inv_mem (hD.left_mem g)) (hδR g) hF.disjoint
    have e : (β g * (ηL' g * ηR' g)⁻¹)⁻¹ * (β g * (ηL g * ηR g)⁻¹) =
        ηL' g * (ηL g)⁻¹ * (ηR' g * (ηR g)⁻¹) := by
      rw [mul_assoc (ηL' g), c1.eq]; group
    rwa [e] at key
  choose v hv using fun g => hF.exists_implements _ (hδL g) _ (hδR g) _ (hboth g)
  have hvR : ∀ g, v g ∈ implementerSubgroup hι π R := fun g => ⟨_, hδR g, hv g⟩
  have hW' : ∀ g, ∀ x ∈ implementerSubgroup hι π R,
      conjBy (W' g) x = v g * conjBy (W g) x * (v g)⁻¹ := fun g x ⟨f, hf, hx⟩ => by
    have hw : hι.Implements Set.univ (fun _ : Unit => ηL' g * (ηL g)⁻¹)
        (π.comp (hι.regionAlgebra Set.univ).subtype)
        fun _ => (v g)⁻¹ * ((W' g)⁻¹ * W g) := by
      have : hι.Implements Set.univ
          (fun _ : Unit => (ηR' g * (ηR g)⁻¹)⁻¹ * (ηL' g * (ηL g)⁻¹ * (ηR' g * (ηR g)⁻¹)))
          (π.comp (hι.regionAlgebra Set.univ).subtype)
          fun _ => (v g)⁻¹ * ((W' g)⁻¹ * W g) := (hv g).inv.mul (hboth g)
      rwa [(hι.commute_of_supportedAut (hδL g) (hδR g) hF.disjoint).eq,
        inv_mul_cancel_left] at this
    have hy : conjBy (W g) x ∈ implementerSubgroup hι π R :=
      ⟨_, mul_mem (mul_mem (hD.right_mem g) (hD.conj_mem (k := g) hf)) (inv_mem (hD.right_mem g)),
        hD.conjBy_implements hF hf hx⟩
    conv_rhs => rw [← conj_eq_of_mem hF (hδL g) hw hy]
    simp only [conjBy]
    group
  have hu'' : ∀ h k, ∃ z, u' h k = Unitary.scalarHom H z *
      (v k * conjBy (W k) (v h) * u h k * (v (h * k))⁻¹) := fun h k => by
    have e : ηR' k * (ηR k)⁻¹ * (ηR k * ((β k)⁻¹ * (ηR' h * (ηR h)⁻¹) * β k) * (ηR k)⁻¹) *
        coneTwist β ηR h k * (ηR' (h * k) * (ηR (h * k))⁻¹)⁻¹ = coneTwist β ηR' h k := by
      simp only [coneTwist]
      group
    have h2 : hι.Implements Set.univ
        (fun _ : Unit => ηR' k * (ηR k)⁻¹ *
          (ηR k * ((β k)⁻¹ * (ηR' h * (ηR h)⁻¹) * β k) * (ηR k)⁻¹) *
          coneTwist β ηR h k * (ηR' (h * k) * (ηR (h * k))⁻¹)⁻¹)
        (π.comp (hι.regionAlgebra Set.univ).subtype)
        fun _ => v k * conjBy (W k) (v h) * u h k * (v (h * k))⁻¹ :=
      (((hv k).mul (hD.conjBy_implements hF (hδR h) (hv h))).mul ((hu h).single k)).mul
        (hv (h * k)).inv
    rw [e] at h2
    exact h2.exists_eq_scalarHom_mul hF.isIrreducibleRep ((hu' h).single k) ()
  choose a ha using hu''
  have hcc := hc.of_change Unitary.scalarHom_mem_center (hD.isTwisting hF hu) hvR
    (fun z => ⟨1, one_mem _, implements_scalarHom fun _ => z⟩) hW' ha
  exact ⟨a, fun g h k => congrFun (congrFun (congrFun
    (IsObstruction.unique Unitary.scalarHom_injective hc' hcc) g) h) k⟩

end IsConeData

end SharedLemmas.Quantum.Lattice
