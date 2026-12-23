import Canon.Lemmas.Soergel.Yified.CochainMap
import Canon.Lemmas.Soergel.LastVariable
import Canon.Lemmas.Soergel.Shear

/-!
# Exterior generators and homotopies with respect to the last variable

Wedging with the exterior generators commutes with the restrictions to the sets that do or do not
contain the last variable and with the change of basis `Soergel.BimoduleComplex.shearFamily`, up
to the exchange of the generators of the last two variables. A pair of maps on the two halves of
the Koszul cochains gives a homotopy that commutes with the Koszul differential.

## Main results

* `Soergel.BimoduleComplex.restrictFamily_shear_wedge_castSucc`,
  `Soergel.BimoduleComplex.restrictFamily_shear_wedge_last`: the old generators in the new basis.
* `Soergel.BimoduleComplex.exists_sub_eq_koszulD_of_shearHalves`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Families

variable {V : Type} [AddCommGroup V] [Module k V]

/-- The generator of the last variable takes the values on the sets without it, with signs, to
the sets with it. -/
theorem familyWedge_last (φ : Finset (Fin (n + 1)) → V) :
    familyWedge k V (Fin.last n) φ =
      inLast k V (signFamily k V (restrictFamily k V (Fin.last n) φ)) := by
  funext I
  rw [familyWedge_apply]
  by_cases h : Fin.last n ∈ I
  · rw [if_pos h, inLast_apply_of_mem h, signFamily_apply, restrictFamily_apply, koszulSign_last,
      map_filter_succAbove_last]
    congr 2
    have e := card_filter_succAbove_of_mem h
    rw [← Finset.card_erase_add_one h] at e
    omega
  · rw [if_neg h, inLast_apply_of_notMem h]

theorem restrictFamily_wedge_castSucc (i : Fin n) (φ : Finset (Fin (n + 1)) → V) :
    restrictFamily k V (Fin.last n) (familyWedge k V i.castSucc φ) =
      familyWedge k V i (restrictFamily k V (Fin.last n) φ) := by
  funext J
  have e : (Fin.last n).succAboveEmb i = i.castSucc := Fin.succAbove_last_apply i
  rw [restrictFamily_apply, familyWedge_apply, familyWedge_apply, ← e]
  by_cases h : i ∈ J
  · rw [if_pos ((Finset.mem_map' _).mpr h), if_pos h, restrictFamily_apply, Finset.map_erase,
      Fin.succAboveEmb_apply, koszulSign_map_succAbove]
  · rw [if_neg fun hc => h ((Finset.mem_map' _).mp hc), if_neg h]

theorem restrictLast_wedge_castSucc (i : Fin n) (φ : Finset (Fin (n + 1)) → V) :
    restrictLast k V (familyWedge k V i.castSucc φ) =
      familyWedge k V i (restrictLast k V φ) := by
  funext J
  have e : (Fin.last n).succAboveEmb i = i.castSucc := Fin.succAbove_last_apply i
  have hne : Fin.last n ≠ (Fin.last n).succAboveEmb i := (Fin.succAbove_ne _ i).symm
  rw [restrictLast_apply, familyWedge_apply, familyWedge_apply, ← e]
  by_cases h : i ∈ J
  · rw [if_pos (Finset.mem_insert_of_mem ((Finset.mem_map' _).mpr h)), if_pos h,
      restrictLast_apply, Finset.map_erase, Finset.erase_insert_of_ne hne,
      Fin.succAboveEmb_apply, koszulSign_insert_of_le (Fin.le_last _), koszulSign_map_succAbove]
  · rw [if_neg fun hc => h ((Finset.mem_map' _).mp
      (Finset.mem_of_mem_insert_of_ne hc hne.symm)), if_neg h]

theorem inLast_wedge (i : Fin n) (c : Finset (Fin n) → V) :
    inLast k V (familyWedge k V i c) = familyWedge k V i.castSucc (inLast k V c) := by
  refine ext_last (k := k) ?_ ?_
  · rw [restrictFamily_inLast, restrictFamily_wedge_castSucc, restrictFamily_inLast, map_zero]
  · rw [restrictLast_inLast, restrictLast_wedge_castSucc, restrictLast_inLast]

theorem restrictLast_wedge_last (φ : Finset (Fin (n + 1)) → V) :
    restrictLast k V (familyWedge k V (Fin.last n) φ) =
      signFamily k V (restrictFamily k V (Fin.last n) φ) := by
  rw [familyWedge_last, restrictLast_inLast]

/-- The values on the sets without the last variable, in the new basis, with the old generators
of the first variables. -/
theorem restrictFamily_shear_wedge_castSucc (i : Fin (n + 1)) (φ : Finset (Fin (n + 2)) → V) :
    restrictFamily k V (Fin.last (n + 1)) (shearFamily k V (familyWedge k V i.castSucc φ)) =
      familyWedge k V i (restrictFamily k V (Fin.last (n + 1)) (shearFamily k V φ)) := by
  rw [restrictFamily_shearFamily, restrictFamily_shearFamily, restrictFamily_wedge_castSucc,
    restrictLast_wedge_castSucc, map_add]
  congr 1
  induction i using Fin.lastCases with
  | last =>
    rw [familyWedge_last, familyWedge_last, restrictFamily_inLast, restrictFamily_inLast]
    simp only [map_zero]
  | cast i => rw [restrictFamily_wedge_castSucc, inLast_wedge]

/-- In the new basis the old generator of the last variable acts on those values as the one of
the variable before it. -/
theorem restrictFamily_shear_wedge_last (φ : Finset (Fin (n + 2)) → V) :
    restrictFamily k V (Fin.last (n + 1))
        (shearFamily k V (familyWedge k V (Fin.last (n + 1)) φ)) =
      familyWedge k V (Fin.last n)
        (restrictFamily k V (Fin.last (n + 1)) (shearFamily k V φ)) := by
  rw [restrictFamily_shearFamily, restrictFamily_shearFamily, restrictLast_wedge_last,
    familyWedge_last, restrictFamily_inLast, zero_add, restrictFamily_signFamily,
    familyWedge_last, map_add (restrictFamily k V (Fin.last n)), restrictFamily_inLast, add_zero]

/-- The signed values on the sets without the last variable, in terms of the new basis. -/
theorem signFamily_restrictFamily (φ : Finset (Fin (n + 2)) → V) :
    signFamily k V (restrictFamily k V (Fin.last (n + 1)) φ) =
      signFamily k V (restrictFamily k V (Fin.last (n + 1)) (shearFamily k V φ)) +
        familyWedge k V (Fin.last n) (restrictLast k V φ) := by
  rw [restrictFamily_shearFamily, map_add, signFamily_inLast, familyWedge_last,
    neg_add_cancel_right]

end Families

section Halves

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem familyWedge_compLeft (g : V →ₗ[k] W) (i : Fin n) (φ : Finset (Fin n) → V) :
    familyWedge k W i (LinearMap.compLeft g (Finset (Fin n)) φ) =
      LinearMap.compLeft g (Finset (Fin n)) (familyWedge k V i φ) := by
  funext I
  rw [familyWedge_apply]
  simp only [LinearMap.compLeft_apply, Function.comp_apply, familyWedge_apply]
  split
  · rw [map_zsmul]
  · exact (map_zero g).symm

/-- The map of families that is `f` on the sets without the last variable and `g` on the sets
with it. -/
def halves (f g : V →ₗ[k] W) :
    (Finset (Fin (n + 1)) → V) →ₗ[k] (Finset (Fin (n + 1)) → W) :=
  inRest k W ∘ₗ LinearMap.compLeft f (Finset (Fin n)) ∘ₗ restrictFamily k V (Fin.last n) +
    inLast k W ∘ₗ LinearMap.compLeft g (Finset (Fin n)) ∘ₗ restrictLast k V

theorem restrictFamily_halves (f g : V →ₗ[k] W) (φ : Finset (Fin (n + 1)) → V) :
    restrictFamily k W (Fin.last n) (halves f g φ) =
      LinearMap.compLeft f (Finset (Fin n)) (restrictFamily k V (Fin.last n) φ) := by
  simp only [halves, LinearMap.add_apply, LinearMap.comp_apply, map_add, restrictFamily_inRest,
    restrictFamily_inLast, add_zero]

theorem restrictLast_halves (f g : V →ₗ[k] W) (φ : Finset (Fin (n + 1)) → V) :
    restrictLast k W (halves f g φ) =
      LinearMap.compLeft g (Finset (Fin n)) (restrictLast k V φ) := by
  simp only [halves, LinearMap.add_apply, LinearMap.comp_apply, map_add, restrictLast_inRest,
    restrictLast_inLast, zero_add]

variable {U : Type} [AddCommGroup U] [Module k U]

theorem halves_compLeft (f g : V →ₗ[k] W) (e : U →ₗ[k] V) (φ : Finset (Fin (n + 1)) → U) :
    halves f g (LinearMap.compLeft e (Finset (Fin (n + 1))) φ) =
      halves (f ∘ₗ e) (g ∘ₗ e) φ := by
  refine ext_last (k := k) ?_ ?_
  · rw [restrictFamily_halves, restrictFamily_halves, restrictFamily_compLeft]
    rfl
  · rw [restrictLast_halves, restrictLast_halves, restrictLast_compLeft]
    rfl

theorem compLeft_halves (f g : V →ₗ[k] W) (e : W →ₗ[k] U) (φ : Finset (Fin (n + 1)) → V) :
    LinearMap.compLeft e (Finset (Fin (n + 1))) (halves f g φ) =
      halves (e ∘ₗ f) (e ∘ₗ g) φ := by
  refine ext_last (k := k) ?_ ?_
  · rw [restrictFamily_halves, restrictFamily_compLeft, restrictFamily_halves]
    rfl
  · rw [restrictLast_halves, restrictLast_compLeft, restrictLast_halves]
    rfl

end Halves

variable {N : BimoduleComplex k (n + 1)}

/-- A map that commutes with the operators `m ↦ x_i m - m x_i`, applied to the values of the
families, commutes with the Koszul differentials. -/
theorem koszulD_compLeft_of_theta {p : ℕ} {P Q : BimoduleComplex k p}
    {g : P.carrier →ₗ[k] Q.carrier} (hg : ∀ i u, g (P.theta i u) = Q.theta i (g u))
    (φ : Finset (Fin p) → P.carrier) :
    Q.koszulD (LinearMap.compLeft g (Finset (Fin p)) φ) =
      LinearMap.compLeft g (Finset (Fin p)) (P.koszulD φ) := by
  funext I
  rw [koszulD_apply, LinearMap.compLeft_apply, Function.comp_apply, koszulD_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_zsmul, hg, LinearMap.compLeft_apply, Function.comp_apply]

/-- A map that commutes with the operators of the first variables commutes with their Koszul
differential. -/
theorem koszulDInit_compLeft_of_theta {g : N.carrier →ₗ[k] N.carrier}
    (hg : ∀ (i : Fin n) u, g (N.theta i.castSucc u) = N.theta i.castSucc (g u))
    (c : Finset (Fin n) → N.carrier) :
    N.koszulDInit (LinearMap.compLeft g (Finset (Fin n)) c) =
      LinearMap.compLeft g (Finset (Fin n)) (N.koszulDInit c) :=
  koszulD_compLeft_of_theta (P := N.restrictVariables (Fin.last n).succAbove)
    (fun i u => by
      show g (N.theta ((Fin.last n).succAbove i) u) = N.theta ((Fin.last n).succAbove i) (g u)
      rw [Fin.succAbove_last_apply]
      exact hg i u) c

/-- A map to a complex over the first variables that commutes with their operators intertwines
the Koszul differentials. -/
theorem koszulD_compLeft_castSucc {C : BimoduleComplex k n} {g : N.carrier →ₗ[k] C.carrier}
    (hg : ∀ (i : Fin n) u, g (N.theta i.castSucc u) = C.theta i (g u))
    (c : Finset (Fin n) → N.carrier) :
    C.koszulD (LinearMap.compLeft g (Finset (Fin n)) c) =
      LinearMap.compLeft g (Finset (Fin n)) (N.koszulDInit c) :=
  koszulD_compLeft_of_theta (P := N.restrictVariables (Fin.last n).succAbove)
    (fun i u => by
      show g (N.theta ((Fin.last n).succAbove i) u) = C.theta i (g u)
      rw [Fin.succAbove_last_apply]
      exact hg i u) c

/-- A map from a complex over the first variables that commutes with their operators intertwines
the Koszul differentials. -/
theorem koszulDInit_compLeft_castSucc {C : BimoduleComplex k n} {g : C.carrier →ₗ[k] N.carrier}
    (hg : ∀ (i : Fin n) c, g (C.theta i c) = N.theta i.castSucc (g c))
    (c : Finset (Fin n) → C.carrier) :
    N.koszulDInit (LinearMap.compLeft g (Finset (Fin n)) c) =
      LinearMap.compLeft g (Finset (Fin n)) (C.koszulD c) :=
  koszulD_compLeft_of_theta (Q := N.restrictVariables (Fin.last n).succAbove)
    (fun i u => by
      show g (C.theta i u) = N.theta ((Fin.last n).succAbove i) (g u)
      rw [Fin.succAbove_last_apply]
      exact hg i u) c

/-- The homotopy given by two maps on the two halves commutes with the Koszul differential. -/
theorem koszulD_halves {f g : N.carrier →ₗ[k] N.carrier}
    (hf : ∀ (i : Fin n) u, f (N.theta i.castSucc u) = N.theta i.castSucc (f u))
    (hg : ∀ (i : Fin n) u, g (N.theta i.castSucc u) = N.theta i.castSucc (g u))
    (hfg : ∀ x, N.theta (Fin.last n) (f x) = g (N.theta (Fin.last n) x))
    (φ : Finset (Fin (n + 1)) → N.carrier) :
    N.koszulD (halves f g φ) = halves f g (N.koszulD φ) := by
  refine ext_last (k := k) ?_ ?_
  · rw [restrictFamily_halves, restrictFamily_last_koszulD, restrictFamily_halves,
      restrictFamily_last_koszulD, koszulDInit_compLeft_of_theta hf]
  · rw [restrictLast_halves, restrictLast_koszulD, restrictLast_halves, restrictFamily_halves,
      restrictLast_koszulD, map_add, koszulDInit_compLeft_of_theta hg, ← signFamily_compLeft]
    congr 2
    exact funext fun J => hfg _

/-- Two identities on the two halves make the difference of the identity and a projection
homotopic to zero on the cocycles. -/
theorem sub_eq_koszulD_of_halves {r s L h β : N.carrier →ₗ[k] N.carrier}
    (hβ : ∀ (i : Fin n) u, β (N.theta i.castSucc u) = N.theta i.castSucc (β u))
    (h₀ : ∀ x, x - r x - (N.d (L x) + L (N.d x)) = β (N.theta (Fin.last n) x))
    (h₁ : ∀ x, x - s x - (N.d (h x) + h (N.d x)) = N.theta (Fin.last n) (β x))
    {φ : Finset (Fin (n + 1)) → N.carrier} (hφ : N.koszulD φ = 0) :
    φ - halves r s φ - (LinearMap.compLeft N.d (Finset (Fin (n + 1))) (halves L h φ) +
        halves L h (LinearMap.compLeft N.d (Finset (Fin (n + 1))) φ)) =
      N.koszulD (inRest k N.carrier (LinearMap.compLeft β (Finset (Fin n))
        (signFamily k N.carrier (restrictLast k N.carrier φ)))) := by
  rw [koszulD_inRest, koszulDInit_compLeft_of_theta hβ,
    ← compLeft_theta_last_restrictFamily N hφ, ← signFamily_compLeft, ← signFamily_compLeft,
    signFamily_signFamily]
  refine ext_last (k := k) ?_ ?_
  · simp only [map_add, map_sub, restrictFamily_inRest, restrictFamily_inLast,
      restrictFamily_halves, restrictFamily_compLeft, add_zero]
    exact funext fun J => h₀ _
  · simp only [map_add, map_sub, restrictLast_inRest, restrictLast_inLast, restrictLast_halves,
      restrictLast_compLeft, zero_add]
    exact funext fun J => h₁ _

/-- The maps `f` and `g` on the two halves in the basis changed by
`Soergel.BimoduleComplex.shearFamily`, in the old basis. -/
def shearHalves {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f g : V →ₗ[k] W) :
    (Finset (Fin (n + 2)) → V) →ₗ[k] (Finset (Fin (n + 2)) → W) :=
  unshearFamily k W ∘ₗ halves f g ∘ₗ shearFamily k V

section ShearHalves

variable {Z : BimoduleComplex k (n + 2)}

theorem koszulD_shearHalves {f g : Z.carrier →ₗ[k] Z.carrier}
    (hf : ∀ (i : Fin (n + 1)) u,
      f (Z.shear.theta i.castSucc u) = Z.shear.theta i.castSucc (f u))
    (hg : ∀ (i : Fin (n + 1)) u,
      g (Z.shear.theta i.castSucc u) = Z.shear.theta i.castSucc (g u))
    (hfg : ∀ x, Z.theta (Fin.last (n + 1)) (f x) = g (Z.theta (Fin.last (n + 1)) x))
    (φ : Finset (Fin (n + 2)) → Z.carrier) :
    Z.koszulD (shearHalves f g φ) = shearHalves f g (Z.koszulD φ) := by
  simp only [shearHalves, LinearMap.comp_apply]
  rw [koszulD_unshearFamily, ← shear_koszulD_shearFamily]
  exact congrArg _ (koszulD_halves (N := Z.shear) hf hg
    (fun x => by rw [shear_theta_last]; exact hfg x) _)

theorem compLeft_shearHalves (f g e : Z.carrier →ₗ[k] Z.carrier)
    (φ : Finset (Fin (n + 2)) → Z.carrier) :
    LinearMap.compLeft e (Finset (Fin (n + 2))) (shearHalves f g φ) =
      shearHalves (e ∘ₗ f) (e ∘ₗ g) φ := by
  simp only [shearHalves, LinearMap.comp_apply]
  rw [← unshearFamily_compLeft, compLeft_halves]

theorem shearHalves_compLeft (f g e : Z.carrier →ₗ[k] Z.carrier)
    (φ : Finset (Fin (n + 2)) → Z.carrier) :
    shearHalves f g (LinearMap.compLeft e (Finset (Fin (n + 2))) φ) =
      shearHalves (f ∘ₗ e) (g ∘ₗ e) φ := by
  simp only [shearHalves, LinearMap.comp_apply]
  rw [shearFamily_compLeft, halves_compLeft]

/-- The two identities in the new basis make a projection homotopic to the identity on the
cocycles. -/
theorem exists_sub_eq_koszulD_of_shearHalves {r s L h β : Z.carrier →ₗ[k] Z.carrier}
    (hβ : ∀ (i : Fin (n + 1)) u,
      β (Z.shear.theta i.castSucc u) = Z.shear.theta i.castSucc (β u))
    (h₀ : ∀ x, x - r x - (Z.d (L x) + L (Z.d x)) = β (Z.theta (Fin.last (n + 1)) x))
    (h₁ : ∀ x, x - s x - (Z.d (h x) + h (Z.d x)) = Z.theta (Fin.last (n + 1)) (β x))
    {φ : Finset (Fin (n + 2)) → Z.carrier} (hφ : Z.koszulD φ = 0) :
    ∃ χ, shearHalves r s φ - φ -
      (LinearMap.compLeft Z.d (Finset (Fin (n + 2))) ((-shearHalves L h) φ) +
        (-shearHalves L h) (LinearMap.compLeft Z.d (Finset (Fin (n + 2))) φ)) = Z.koszulD χ := by
  have key := sub_eq_koszulD_of_halves (N := Z.shear) (r := r) (s := s) (L := L) (h := h) hβ
    (fun x => (h₀ x).trans (by rw [shear_theta_last]))
    (fun x => (h₁ x).trans (by rw [shear_theta_last]))
    (φ := shearFamily k Z.carrier φ) (by rw [shear_koszulD_shearFamily, hφ, map_zero])
  have key' := congrArg (fun c => -unshearFamily k Z.carrier c) key
  simp only [map_add, map_sub, unshearFamily_shearFamily] at key'
  refine ⟨-unshearFamily k Z.carrier (inRest k Z.carrier (LinearMap.compLeft β _
    (signFamily k Z.carrier (restrictLast k Z.carrier (shearFamily k Z.carrier φ))))), ?_⟩
  rw [map_neg, koszulD_unshearFamily]
  refine Eq.trans ?_ key'
  simp only [shearHalves, LinearMap.neg_apply, LinearMap.comp_apply, map_neg,
    unshearFamily_compLeft, shearFamily_compLeft]
  abel

end ShearHalves

end BimoduleComplex

end Soergel
