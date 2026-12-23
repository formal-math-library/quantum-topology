/-
The product criterion up to a relation in a bi-orderable group.
-/
import Canon.Lemmas.TwistedAlexander.Detection.Criterion
import Canon.Lemmas.TwistedAlexander.Detection.RelatorCriterion

/-!
# The product criterion up to a relation along a chain

In a finitely generated bi-orderable group with a chain the product criterion up to a relation
applies as soon as every nonempty open set of characters of a term has one that vanishes on the
conjugates of elements `τ`, one for each coset, with `1 - τ` in the right ideal of the relation
and primitive in that term.

* `TwistedAlexanderB.Detection.mem_closure_of_relator_of_biOrderable`
-/

noncomputable section

open MonoidAlgebra VirtualFibring

namespace TwistedAlexanderB.Detection

/-- **The product criterion up to a relation in a bi-orderable group.** -/
theorem mem_closure_of_relator_of_biOrderable {G : Type} [Group G] [Group.FG G]
    (hbi : Group.BiOrderable G) {N : ℕ → Subgroup G} (hch : IsChain N) (hN0 : N 0 = ⊤)
    (hNn : ∀ i, (N i).Normal) (hNf : ∀ i, (N i).FiniteIndex)
    (hNd : ∀ i, ∃ d, derivedSeries G d ≤ N i)
    {n l κ : Type*} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l] (x : n → G) (y : l → G)
    (ρ : Matrix κ n (MonoidAlgebra ℤ G)) (P : Matrix κ l (MonoidAlgebra ℤ G))
    (R : l → MonoidAlgebra ℤ G)
    (hrel : ∀ r, ∑ j, ρ r j * (MonoidAlgebra.single (x j) 1 - 1) =
      ∑ i, P r i * (MonoidAlgebra.single (y i) 1 - 1))
    (hR : ∑ i, R i * (MonoidAlgebra.single (y i) 1 - 1) = 0)
    (hspan : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S] (β : G →* S) (j : n),
      (Pi.single j 1 : n → MonoidAlgebra ℤ S) ∈
        Submodule.span (MonoidAlgebra ℤ S) (Set.range fun r i => mapDomainRingHom ℤ β (ρ r i)))
    (hsolve : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S] (β : G →* S),
      ∃ (w : n → l → MonoidAlgebra ℤ S) (z : κ → MonoidAlgebra ℤ S), ∀ r i,
        mapDomainRingHom ℤ β (P r i) =
          ∑ j, mapDomainRingHom ℤ β (ρ r j) * w j i + z r * mapDomainRingHom ℤ β (R i))
    (hcol : ∀ (m : ℕ) (U : Set (RealChars (N m))), IsOpen U → U.Nonempty → ∃ ψ ∈ U,
      ∀ c : G ⧸ N m, ∃ (τ : N m) (θ : N m →* Multiplicative ℤ) (v : l → MonoidAlgebra ℤ G),
        θ τ = Multiplicative.ofAdd 1 ∧
          (∀ (g : G), (g : G ⧸ N m) = c → ∀ hk : g * τ * g⁻¹ ∈ N m, ψ.1 ⟨_, hk⟩ = 0) ∧
          ∑ i, R i * v i = 1 - MonoidAlgebra.single (τ : G) 1)
    (k : n) : x k ∈ Subgroup.closure (Set.range y) := by
  classical
  obtain ⟨D, _, _, ι, -, hι⟩ := exists_cosetIndependent hbi
  have hres : ∀ g : G, g ≠ 1 →
      ∃ (L : Subgroup G) (_ : L.FiniteIndex) (d : ℕ), derivedSeries G d ≤ L ∧ g ∉ L := by
    intro g hg
    obtain ⟨i, hi⟩ := not_forall.1 fun h => hg (hch.separated g h)
    obtain ⟨d, hd⟩ := hNd i
    exact ⟨N i, hNf i, d, hd, hi⟩
  refine mem_closure_of_relator hres x y ρ P R hrel hR hspan hsolve (closureHom ι) (fun W => ?_) k
  obtain ⟨m, U, hopen, hne, hU⟩ := exists_isOpen_forall_height hι hch hN0 W
  obtain ⟨ψ, hψ, hτ⟩ := hcol m U hopen hne
  obtain ⟨φ, F, F', hφ, hF, hF', hleft, happ⟩ := hU ψ hψ
  obtain ⟨d₀, hd₀⟩ := hNd m
  let χ : N m →* Multiplicative ℝ :=
    MonoidHom.mk' (fun k => Multiplicative.ofAdd (ψ.1 k)) fun a b => by rw [ψ.map_mul, ofAdd_add]
  refine ⟨N m, hNn m, hNf m, d₀, χ, φ, F, F', hd₀, hφ, hF, hF', hleft, fun c => ?_, happ⟩
  obtain ⟨τ, θ, v, hθ, hψτ, hv⟩ := hτ c
  refine ⟨τ, θ, fun i => mapRingHom G (Int.castRingHom ℚ) (v i), hθ, fun g hg => ?_, ?_⟩
  · have hk : g * τ * g⁻¹ ∈ N m := (hNn m).conj_mem _ τ.2 g
    rw [show g * (τ : G) = (⟨_, hk⟩ : N m) * g by simp, hφ, hψτ g hg hk, zero_add]
  · simpa [map_sum] using congrArg (mapRingHom G (Int.castRingHom ℚ)) hv

end TwistedAlexanderB.Detection
