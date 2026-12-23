import Canon.Lemmas.SmallIndexSubfactors.BoxCentres.EndCentre
import Canon.Lemmas.Subfactor.LabelGraph.Multiplicity
import Canon.Lemmas.Subfactor.PrincipalGraphUnique

/-!
# Centres of the bimodule maps of the tensor powers

For a subalgebra with a principal graph, the centre of the maps of a tensor power as an `N`-`N`
bimodule has at least as many dimensions as the graph has vertices at the end of walks of that
length; for a dual principal graph, the centre of its maps as an `M`-`M` bimodule has at most as
many dimensions as the graph has `M`-`M` vertices.

## Main results

* `SmallIndexSubfactors.card_le_finrank_center_bimodule`
* `SmallIndexSubfactors.finrank_center_bimodule_le`
-/

open scoped TensorProduct

universe u v

namespace SmallIndexSubfactors

open Subfactor

/-- Walks give nonzero numbers of walks. -/
theorem walkCount_ne_zero_of_path {V : Type v} [Finite V] {Γ : PointedGraph V} :
    ∀ {n : ℕ} (p : Fin (n + 1) → V), p 0 = Γ.base →
      (∀ i : Fin n, Γ.adj (p i.succ) (p i.castSucc) ≠ 0) → Γ.walkCount n (p (Fin.last n)) ≠ 0
  | 0, p, h0, _ => by
    rw [show p (Fin.last 0) = Γ.base from h0, Γ.walkCount_zero_base]
    exact one_ne_zero
  | n + 1, p, h0, hp => by
    have := Fintype.ofFinite V
    rw [Γ.walkCount_succ, finsum_eq_sum_of_fintype]
    refine fun h => mul_ne_zero (walkCount_ne_zero_of_path (fun i => p i.castSucc)
      (by simpa using h0) fun i => hp i.castSucc) (hp (Fin.last n))
      (Finset.sum_eq_zero_iff.1 h (p (Fin.last n).castSucc) (Finset.mem_univ _))

variable {A : Type u} [Ring A] [Algebra ℂ A] {N : Subalgebra ℂ A} {V : Type v}
  {Γ : PointedGraph V}

/-- **Vertices of the principal graph bound the centre of the maps of a tensor power from
below.** -/
theorem card_le_finrank_center_bimodule {E : A →ₗ[ℂ] A} (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) (hEN : ∀ x, E x ∈ N) {κ : Type*} [Fintype κ]
    (b bs : κ → A) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
    (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
    (hPN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hPM : TensorPowerSucc.IsSchurSemisimple N N ⊤) {X : V → Label N N}
    (hL : IsLabelling N N Γ X) (hbase : (X Γ.base).Iso (Sum.inl (unitSubBimodule N N N)))
    (n : ℕ) [FiniteDimensional ℂ (Subalgebra.center ℂ
      (Module.End (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N n)))]
    {m : ℕ} (f : Fin m → V) (hf : Function.Injective f)
    (hwalk : ∀ i, Γ.walkCount (2 * n + 2) (f i) ≠ 0) :
    m ≤ Module.finrank ℂ (Subalgebra.center ℂ
      (Module.End (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N n))) := by
  have := (hPN n).1
  have key : ∀ i, ∃ (L : SubBimodule N N N)
      (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N n)),
      X (f i) = Sum.inl L ∧ IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S ∧
        Nonempty (↥L.2 ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥S) := by
    intro i
    obtain ⟨L, hX⟩ : ∃ L, X (f i) = Sum.inl L := by
      rcases hX : X (f i) with L | S
      · exact ⟨L, rfl⟩
      · exact absurd (Γ.walkCount_eq_zero_of_colour (fun v => (X v).isLeft)
          (fun v w h => TensorPowerSucc.adj_eq_zero_of_isLeft_eq hL h)
          (TensorPowerSucc.isLeft_base hbase) (2 * n + 2) (f i)
          (by simp [hX, Nat.odd_add_one])) (hwalk i)
    have hLs : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥L.2 := by
      have h := hL.1 (f i)
      rw [hX] at h
      exact h
    have h1 := (TensorPowerSucc.finrank_tensorPowerSucc_eq_walkCount hEl hEr hEN b bs hb hbs
      hPN hPM hL hbase n).2 _ _ hX
    rw [TensorPowerSucc.finrank_linearMap_comm_inl hPN hL _ hX] at h1
    obtain ⟨g, hg⟩ : ∃ g : ↥L.2 →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ]
        ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N n)), g ≠ 0 := by
      by_contra! h
      have : Subsingleton (↥L.2 →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ]
          ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N n))) :=
        ⟨fun a a' => (h a).trans (h a').symm⟩
      exact hwalk i (h1.symm.trans Module.finrank_zero_of_subsingleton)
    let g' : ↥L.2 →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPowerSucc N n := (Submodule.subtype _).comp g
    have hg' : g' ≠ 0 := fun h =>
      hg (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h x : g' x = 0))
    obtain ⟨S, hS, e⟩ := exists_simple_submodule_equiv (R := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
      (X := TensorPowerSucc N n) (S := ↥L.2) g' hg'
    exact ⟨L, S, hX, hS, e⟩
  choose L S hX hS g using key
  have h := card_le_finrank_center_end (K := ℂ) S hS fun i j ⟨t⟩ => hf (hL.2.1 _ _ (by
    rw [hX i, hX j]
    exact ⟨(g i).some.trans (t.trans (g j).some.symm)⟩))
  rwa [Fintype.card_fin] at h

/-- **`M`-`M` vertices of the dual principal graph bound the centre of the maps of a tensor power
from above.** -/
theorem finrank_center_bimodule_le (hPQ : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    {X : V → Label N ⊤} (hL : IsLabelling N ⊤ Γ X)
    (hbase : (X Γ.base).Iso (Sum.inr (unitSubBimodule N ⊤ ⊤))) (n : ℕ) (s : Finset V)
    (hs : ∀ v ∉ s, ∃ k, Odd k ∧ Γ.walkCount k v ≠ 0) :
    Module.finrank ℂ (Subalgebra.center ℂ (Module.End
      (↥(⊤ : Subalgebra ℂ A) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ A))ᵐᵒᵖ) (TensorPowerSucc N n))) ≤
      s.card := by
  classical
  have hcol : ∀ v w, (X v).isRight = (X w).isRight → Γ.adj v w = 0 := by
    intro v w h
    rw [hL.2.2.2 v w]
    rcases hv : X v with L | L <;> rcases hw : X w with L' | L' <;>
      simp_all [Label.edges]
  have hbr : (X Γ.base).isRight = true := by
    rcases hX : X Γ.base with L | L
    · rw [hX] at hbase
      exact hbase.elim
    · rfl
  have hmem : ∀ v, (X v).isRight = true → v ∈ s := fun v hv => by
    by_contra h
    obtain ⟨k, hk, hwalk⟩ := hs v h
    exact hwalk (Γ.walkCount_eq_zero_of_colour (fun v => (X v).isRight) hcol hbr k v
      (by simp [hv, hk]))
  have := (hPQ n).1
  have key : ∀ S : {S : Submodule (↥(⊤ : Subalgebra ℂ A) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ A))ᵐᵒᵖ)
      (TensorPowerSucc N n) //
        IsSimpleModule (↥(⊤ : Subalgebra ℂ A) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ A))ᵐᵒᵖ) S},
      ∃ v : s, Label.Iso (Sum.inr ⟨n.succPNat, S.1⟩ : Label N ⊤) (X v) := fun S => by
    obtain ⟨v, hv⟩ := hL.2.2.1 (Sum.inr ⟨n.succPNat, S.1⟩) S.2
    refine ⟨⟨v, hmem v ?_⟩, hv⟩
    rcases hX : X v with L | L
    · rw [hX] at hv
      exact hv.elim
    · rfl
  choose cls hcls using key
  refine (finrank_center_end_le (K := ℂ) (hPQ n).2.2 cls fun S S' h => ?_).trans
    (le_of_eq (Fintype.card_coe s))
  have hc := hcls S
  rw [h] at hc
  exact Label.iso_trans hc (Label.iso_symm (hcls S'))

end SmallIndexSubfactors
