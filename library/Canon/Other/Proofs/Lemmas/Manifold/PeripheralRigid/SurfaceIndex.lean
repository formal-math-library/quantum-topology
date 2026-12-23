import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.BoundaryMarking
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfGroupIso

/-!
# Injective maps of boundary path classes of surfaces

Let the path classes between boundary points of a surface map injectively to those of a surface
whose components are marked or are discs, compatibly with composition and with a homeomorphism of
the boundaries. The boundary relation of a component forces its group to map onto, and all
circles of the component of the image to take part; so the map is bijective. This is the index
one step for surfaces, without covers or degrees.

## Main results

* `Canon.bijective_of_boundaryMarking`
* `Canon.exists_boundaryPathIso_of_injective`
-/

noncomputable section

open Function
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans refl_trans trans_refl)

namespace Canon

open AxisPunctures (tie tieHom tieHom_apply exists_tie_eq_conj)

variable {A M A' M' : Type*} [TopologicalSpace A] [TopologicalSpace M] [TopologicalSpace A']
  [TopologicalSpace M'] {i : C(A, M)} {i' : C(A', M')} {b : A ≃ₜ A'}

/-- An injective map of the boundary path classes of a surface to those of another, compatible
with composition and with a homeomorphism of the boundaries, is bijective, when each component of
the source has a boundary relation and each component of the target is marked or is simply
connected with connected boundary. -/
theorem bijective_of_boundaryMarking (hR : ∀ a, Nonempty (BoundaryRelation i a))
    (hM' : ∀ a', Nonempty (BoundaryMarking i' a') ∨ Subsingleton (FundamentalGroup M' (i' a')) ∧
      ∀ y, Joined (i' a') (i' y) → Joined a' y)
    (φ : ∀ x y, Quotient (i x) (i y) → Quotient (i' (b x)) (i' (b y)))
    (htrans : ∀ x y z γ δ, φ x z (γ.trans δ) = (φ x y γ).trans (φ y z δ))
    (hbdry : ∀ x y (α : Quotient x y), φ x y (α.map i) = (α.map (b : C(A, A'))).map i')
    (hinj : ∀ x y, Injective (φ x y)) (x y : A) : Bijective (φ x y) := by
  classical
  have hrefl : ∀ x, φ x x (.refl _) = .refl _ := fun x => hbdry x x (.refl _)
  have hsymm : ∀ x y (γ : Quotient (i x) (i y)), φ y x γ.symm = (φ x y γ).symm := fun x y γ => by
    have h := htrans y x y γ.symm γ
    rw [symm_trans, hrefl] at h
    rw [← trans_refl (φ y x γ.symm), ← trans_symm (φ x y γ), ← trans_assoc, ← h, refl_trans]
  have key : ∀ a, Surjective (φ a a) ∧
      ∀ y, Joined (i' (b a)) (i' (b y)) → Joined (i a) (i y) := by
    intro a
    rcases hM' (b a) with ⟨⟨P⟩⟩ | ⟨hsub, hjoin⟩
    swap
    · exact ⟨fun η => ⟨.refl _, Subsingleton.elim (α := FundamentalGroup M' (i' (b a))) _ _⟩,
        fun y hy => by simpa using ((hjoin _ hy).map b.symm.continuous).map i.continuous⟩
    have hjoin : ∀ y, Nonempty (Quotient (i a) (i y)) → Joined (i' (b a)) (i' (b y)) := by
      rintro y ⟨q⟩
      obtain ⟨p⟩ := φ a y q
      exact ⟨p⟩
    obtain ⟨R⟩ := hR a
    -- every circle of the relation goes to one of the marking
    choose σ hσ using fun j => P.exists_joined (b (R.point j)) (hjoin _ ⟨R.path j⟩)
    have hσinj : Injective σ := fun j k h => by_contra fun hne => R.not_joined hne (by
      have : Joined (b (R.point j)) (b (R.point k)) := (hσ j).trans (h ▸ (hσ k).symm)
      simpa using this.map b.symm.continuous)
    let s : ∀ j, Quotient (b (R.point j)) (P.point (σ j)) := fun j => .mk (hσ j).somePath
    -- the loop of the marking, read at the circle of the relation
    let eq : ∀ y : A, Quotient y y ≃ Quotient (b y) (b y) := fun y =>
      quotientHomeomorphEquiv b rfl rfl
    have heq : ∀ y (c : Quotient y y), eq y c = c.map (b : C(A, A')) := fun y c =>
      Path.Homotopic.Quotient.cast_rfl_rfl _
    let d : ∀ j, Quotient (R.point j) (R.point j) := fun j =>
      (eq _).symm (((s j).trans (P.loop (σ j))).trans (s j).symm)
    have hd : ∀ j, (d j).map (b : C(A, A')) = ((s j).trans (P.loop (σ j))).trans (s j).symm :=
      fun j => (heq _ _).symm.trans ((eq _).apply_symm_apply _)
    have hmapinj : ∀ y, Injective (FundamentalGroup.map (b : C(A, A')) y) := fun y c c' h =>
      (eq y).injective ((heq y c).trans (h.trans (heq y c').symm))
    have hpow : ∀ j, ∃ n : ℤ, FundamentalGroup.fromPath (R.loop j) =
        FundamentalGroup.fromPath (d j) ^ n := by
      intro j
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
        (P.mem_zpowers (σ j) (tie (s j).symm ((R.loop j).map (b : C(A, A')))))
      refine ⟨n, hmapinj _ ?_⟩
      rw [map_zpow]
      have e := congrArg (tieHom (s j)) hn
      rw [map_zpow, tieHom_apply] at e
      have hdd : FundamentalGroup.map (b : C(A, A')) _ (FundamentalGroup.fromPath (d j)) =
          tie (s j) (P.loop (σ j)) := hd j
      rw [hdd, e]
      show (R.loop j).map (b : C(A, A')) =
        ((s j).trans (((s j).symm.trans ((R.loop j).map (b : C(A, A')))).trans (s j).symm.symm)).trans
          (s j).symm
      generalize (R.loop j).map (b : C(A, A')) = c
      induction s j using Path.Homotopic.Quotient.ind with | mk q => ?_
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm,
        Path.Homotopic.Quotient.mk_symm]
      simp only [trans_assoc, trans_symm, trans_refl]
      rw [← trans_assoc, trans_symm, refl_trans]
    choose n hn using hpow
    have hn0 : ∀ j, n j ≠ 0 := fun j h => R.loop_ne_one j ((hn j).trans (by rw [h, zpow_zero]))
    -- the homomorphism to the free group
    let f₀ : FundamentalGroup M (i a) →* FundamentalGroup M' (i' (b a)) :=
      MonoidHom.mk' (fun g => φ a a g) fun g h => htrans a a a h g
    let f : FundamentalGroup M (i a) →* FreeGroup P.gen :=
      P.equiv.symm.toMonoidHom.comp f₀
    let k : ∀ j, FundamentalGroup A (R.point j) →* FundamentalGroup M (i a) := fun j =>
      (tieHom (R.path j)).comp (FundamentalGroup.map i _)
    have hk : ∀ j, ∃ u, f (k j (FundamentalGroup.fromPath (d j))) =
        u * FreeGroup.mk (P.word (σ j)) * u⁻¹ := by
      intro j
      let w := (φ a _ (R.path j)).trans ((s j).map i')
      have e : φ a a ((R.path j).trans ((d j).map i) |>.trans (R.path j).symm) =
          tie w ((P.loop (σ j)).map i') := by
        rw [htrans, htrans, hsymm, hbdry, hd, quotient_map_trans, quotient_map_trans,
          quotient_map_symm]
        show _ = (w.trans _).trans w.symm
        simp only [w]
        generalize φ a (R.point j) (R.path j) = q
        generalize (s j).map i' = t
        induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
        induction t using Path.Homotopic.Quotient.ind with | mk t => ?_
        simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
          Path.trans_symm]
        simp only [Path.Homotopic.Quotient.mk_trans, trans_assoc]
      obtain ⟨g, hg⟩ := exists_tie_eq_conj (c := (P.loop (σ j)).map i') (d := (P.loop (σ j)).map i')
        w (P.path (σ j)) (.refl _) (by rw [trans_refl, refl_trans])
      refine ⟨P.equiv.symm g, P.equiv.injective ?_⟩
      rw [map_mul, map_mul, map_inv, P.equiv.apply_symm_apply, P.equiv_word, ← hg, ← e]
      exact P.equiv.apply_symm_apply _
    choose u hu using hk
    -- indexed by the circles of the marking
    let J : Finset P.circles := Finset.univ.image σ
    let u' := extend σ u fun _ => 1
    let k' := extend σ (fun j => k j (FundamentalGroup.fromPath (d j))) fun _ => 1
    let ε' := extend σ (fun j => R.coeff j * n j) fun _ => 1
    have hsum : ∑ c ∈ J, ε' c • Additive.ofMul (Abelianization.of (k' c)) = 0 := by
      rw [Finset.sum_image hσinj.injOn]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) R.sum_eq_zero
      simp only [ε', k', hσinj.extend_apply]
      rw [mul_smul, ← ofMul_zpow, ← map_zpow, ← map_zpow, ← hn]
      rfl
    obtain ⟨hrange, hall⟩ := P.isBoundarySystem.range_eq_top_of_sum_eq_zero f
      (J := J) (Finset.univ_nonempty.image σ) u' k' ε'
      (fun c hc => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
        simp only [ε', hσinj.extend_apply]
        exact mul_ne_zero (R.coeff_ne_zero j) (hn0 j))
      (fun c hc => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
        simp only [u', k', hσinj.extend_apply]
        exact hu j)
      hsum
    refine ⟨fun η => ?_, fun y hy => ?_⟩
    · obtain ⟨g, hg⟩ := MonoidHom.range_eq_top.1 hrange (P.equiv.symm η)
      exact ⟨g, P.equiv.symm.injective hg⟩
    · obtain ⟨c, hc⟩ := P.exists_joined (b y) hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hall c)
      have hy : Joined y (R.point j) := by
        simpa using (hc.trans (hσ j).symm).map b.symm.continuous
      obtain ⟨p⟩ := R.path j
      exact Joined.trans ⟨p⟩ (hy.map i.continuous).symm
  refine ⟨hinj x y, fun η => ?_⟩
  obtain ⟨p⟩ := η
  obtain ⟨q⟩ := (key x).2 y ⟨p⟩
  obtain ⟨g, hg⟩ := (key x).1 (Quotient.trans (.mk p) (φ x y (.mk q)).symm)
  exact ⟨g.trans (.mk q), by rw [htrans, hg, trans_assoc, symm_trans, trans_refl]; rfl⟩

/-- Such a map is an isomorphism of the boundary path structures. -/
theorem exists_boundaryPathIso_of_injective (hR : ∀ a, Nonempty (BoundaryRelation i a))
    (hM' : ∀ a', Nonempty (BoundaryMarking i' a') ∨ Subsingleton (FundamentalGroup M' (i' a')) ∧
      ∀ y, Joined (i' a') (i' y) → Joined a' y)
    (φ : ∀ x y, Quotient (i x) (i y) → Quotient (i' (b x)) (i' (b y)))
    (htrans : ∀ x y z γ δ, φ x z (γ.trans δ) = (φ x y γ).trans (φ y z δ))
    (hbdry : ∀ x y (α : Quotient x y), φ x y (α.map i) = (α.map (b : C(A, A'))).map i')
    (hinj : ∀ x y, Injective (φ x y)) :
    ∃ Θ : BoundaryPathIso i i' (b : C(A, A')), ∀ x y γ, Θ.toEquiv x y γ = φ x y γ :=
  ⟨⟨fun x y => Equiv.ofBijective _
    (bijective_of_boundaryMarking hR hM' φ htrans hbdry hinj x y), htrans, hbdry⟩,
    fun _ _ _ => rfl⟩

end Canon
