/-
Descent of path transports along maps with local transports.
-/
import Canon.Lemmas.SpinTQFT.Rigid.SeamFrames
import Canon.Lemmas.FundamentalGroup.FibreLoop
import Canon.Lemmas.Topology.PathLiftLocal

/-!
# Descent of path transports

Let `π : X → B` be a map with local transports whose fibres are path connected and not empty.  A
path transport on `X` with values in an abelian group that is trivial on the loops of every fibre
is a gauge transform of the pull-back of one on `B`: every path of `B` lifts, and two lifts with
the same ends differ by a loop of a fibre.  The gauge transformation may be taken trivial on a set
on which `π` is injective.

## Main results

* `PathTransport.exists_descend`
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

universe u v

namespace PathTransport

variable {X B : Type u} [TopologicalSpace X] [TopologicalSpace B] {G : Type v} [CommGroup G]

/-- **Descent of path transports.** -/
theorem exists_descend (π : C(X, B))
    (htr : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ T : X → B → X,
      ContinuousOn (fun z : X × B => T z.1 z.2) {z | π z.1 ∈ U ∧ z.2 ∈ U} ∧
      (∀ q b', π q ∈ U → b' ∈ U → π (T q b') = b') ∧ ∀ q, π q ∈ U → T q (π q) = q)
    (hsurj : Surjective π)
    (hconn : ∀ z z' : X, π z = π z' → ∃ Γ : Path z z', ∀ t, π (Γ t) = π z)
    (τ : PathTransport X G)
    (hfib : ∀ (z : X) (ℓ : Path z z), (∀ t, π (ℓ t) = π z) → τ.toFun ℓ = 1)
    {A : Set X} (hA : A.InjOn π) :
    ∃ (ρ : PathTransport B G) (u : X → G), (∀ a ∈ A, u a = 1) ∧ τ = (ρ.comap π).gauge u := by
  classical
  -- a chosen point over every point, in `A` where possible
  have hsec : ∀ b, ∃ z, π z = b ∧ ∀ a ∈ A, π a = b → a = z := fun b => by
    by_cases h : ∃ a ∈ A, π a = b
    · obtain ⟨a, ha, hab⟩ := h
      exact ⟨a, hab, fun a' ha' h' => hA ha' ha (h'.trans hab.symm)⟩
    · exact ⟨(hsurj b).choose, (hsurj b).choose_spec, fun a ha hab => (h ⟨a, ha, hab⟩).elim⟩
  choose s hs hsA using hsec
  -- paths lift
  have hlift : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∀ δ : C(I, B), (∀ t, δ t ∈ U) →
      ∀ (t₀ : I) (q : X), π q = δ t₀ → ∃ m : C(I, X), m t₀ = q ∧ ∀ t, π (m t) = δ t := by
    intro b
    obtain ⟨U, hUo, hbU, T, hTc, hT, hT'⟩ := htr b
    refine ⟨U, hUo, hbU, fun δ hδ t₀ q hq => ⟨⟨fun t => T q (δ t), ?_⟩, ?_, fun t => ?_⟩⟩
    · exact hTc.comp_continuous (continuous_const.prodMk δ.continuous)
        fun t => ⟨hq ▸ hδ t₀, hδ t⟩
    · show T q (δ t₀) = q
      rw [← hq]
      exact hT' q (hq ▸ hδ t₀)
    · exact hT q _ (hq ▸ hδ t₀) (hδ t)
  -- the lifts of a path
  have hex : ∀ {a b : B} (γ : Path a b), ∃ Γ : Path (s a) (s b),
      ((Γ.map π.continuous).cast (hs a).symm (hs b).symm).Homotopic γ := by
    intro a b γ
    obtain ⟨m, hm0, hm⟩ := ContinuousMap.exists_lift_of_forall_local hlift γ.toContinuousMap (s a)
      ((hs a).trans γ.source.symm)
    have h1 : π (m 1) = b := (hm 1).trans γ.target
    obtain ⟨V, hV⟩ := hconn (m 1) (s b) (h1.trans (hs b).symm)
    let m' : Path (s a) (m 1) := ⟨m, hm0, rfl⟩
    refine ⟨m'.trans V, ?_⟩
    have he : ((m'.trans V).map π.continuous).cast (hs a).symm (hs b).symm =
        γ.trans (Path.refl b) := by
      refine Path.ext (funext fun t => ?_)
      show π (m'.trans V t) = γ.trans (Path.refl b) t
      simp only [Path.trans_apply]
      split_ifs with ht
      · exact hm _
      · exact (hV _).trans h1
    rw [he]
    exact ⟨Path.Homotopy.transRefl _⟩
  -- two lifts have one transport
  have hkey : ∀ {z z' : X} (Γ Γ' : Path z z'),
      (Γ.map π.continuous).Homotopic (Γ'.map π.continuous) → τ.toFun Γ = τ.toFun Γ' := by
    intro z z' Γ Γ' h
    have hnull : ((Γ.trans Γ'.symm).map π.continuous).Homotopic (Path.refl (π z)) := by
      rw [Path.map_trans]
      exact (Path.Homotopic.hcomp h (Path.Homotopic.refl _)).trans
        (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm _⟩)
    obtain ⟨ℓ, hℓ, he⟩ := FundamentalGroup.exists_path_fiber_of_map_eq_one π htr z
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Γ.trans Γ'.symm)))
      (Path.Homotopic.Quotient.eq.2 hnull)
    have hh : ℓ.Homotopic (Γ.trans Γ'.symm) := Path.Homotopic.Quotient.eq.1 he
    have h1 : τ.toFun (Γ.trans Γ'.symm) = 1 := (τ.map_homotopic hh).symm.trans (hfib z ℓ hℓ)
    rw [τ.map_trans, toFun_symm, mul_inv_eq_one] at h1
    exact h1
  let L : ∀ {a b : B}, Path a b → Path (s a) (s b) := fun γ => (hex γ).choose
  have hL : ∀ {a b : B} (γ : Path a b),
      ((L γ).map π.continuous).Homotopic (γ.cast (hs a) (hs b)) := fun {a b} γ =>
    (hex γ).choose_spec.pathCast (hs a) (hs b)
  -- the paths in the fibres to the chosen points
  have hV : ∀ z : X, ∃ Γ : Path (s (π z)) z, ∀ t, π (Γ t) = π z := fun z => by
    obtain ⟨Γ, hΓ⟩ := hconn (s (π z)) z (hs _)
    exact ⟨Γ, fun t => (hΓ t).trans (hs _)⟩
  choose V hV using hV
  let ρ : PathTransport B G :=
    { toFun := fun {a b} γ => τ.toFun (L γ)
      map_trans := fun {a b c} γ γ' => by
        rw [← τ.map_trans]
        refine hkey _ _ ((hL _).trans ?_)
        rw [Path.map_trans]
        refine Path.Homotopic.trans ?_ (Path.Homotopic.hcomp (hL γ).symm (hL γ').symm)
        rw [show (γ.trans γ').cast (hs a) (hs c) = (γ.cast (hs a) (hs b)).trans
            (γ'.cast (hs b) (hs c)) from Path.ext (funext fun t => by
          show (γ.trans γ') t = _
          simp only [Path.trans_apply]
          rfl)]
      map_homotopic := fun {a b γ γ'} h =>
        hkey _ _ (((hL γ).trans (h.pathCast _ _)).trans (hL γ').symm) }
  refine ⟨ρ, fun z => τ.toFun (V z), fun a ha => ?_, ext' fun {z z'} Γ => ?_⟩
  · have hsa : s (π a) = a := (hsA _ a ha rfl).symm
    exact (τ.toFun_congr (V a) ((V a).cast hsa.symm rfl) fun _ => rfl).trans
      (hfib a ((V a).cast hsa.symm rfl) fun t => hV a t)
  · rw [gauge_toFun]
    have h : τ.toFun (L (Γ.map π.continuous)) =
        τ.toFun (((V z).trans Γ).trans (V z').symm) := by
      refine hkey _ _ ((hL _).trans ?_)
      rw [show (((V z).trans Γ).trans (V z').symm).map π.continuous =
          (((Path.refl (π z)).trans (Γ.map π.continuous)).trans (Path.refl (π z'))).cast
            (hs _) (hs _) from Path.ext (funext fun t => by
        show π (((V z).trans Γ).trans (V z').symm t) =
          (((Path.refl (π z)).trans (Γ.map π.continuous)).trans (Path.refl (π z'))) t
        simp only [Path.trans_apply]
        split_ifs
        · exact hV z _
        · rfl
        · exact hV z' _)]
      exact Path.Homotopic.pathCast (Path.Homotopic.symm
        (Path.Homotopic.trans ⟨Path.Homotopy.transRefl _⟩ ⟨Path.Homotopy.reflTrans _⟩)) _ _
    rw [τ.map_trans, τ.map_trans, toFun_symm] at h
    show τ.toFun Γ = (τ.toFun (V z))⁻¹ * τ.toFun (L (Γ.map π.continuous)) * τ.toFun (V z')
    rw [h]
    group

end PathTransport

end
