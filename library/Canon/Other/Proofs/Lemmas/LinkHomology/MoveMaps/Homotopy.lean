import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovChains
import Canon.Other.Proofs.Lemmas.LinkHomology.SupportedChains
import Canon.Other.Proofs.LinkHomology.Khovanov.ChainMap

/-!
# Homotopic chain maps of Khovanov complexes

Chain maps that differ by `d l + l d` agree on homology. Two chain maps that agree on the image of
a homotopy inverse of one of them differ in this way.
-/

namespace Canon.LinkHomology

open KhovanovGenerator LinearMap

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}

variable (R D D') in
/-- Two maps of Khovanov complexes that differ by `d l + l d`. -/
def AreChainHomotopic (φ ψ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D'.toUnorientedDiagram → R)) : Prop :=
  ∃ l, φ - ψ = khovanovDifferential R D' ∘ₗ l + l ∘ₗ khovanovDifferential R D

variable {φ ψ χ f : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D'.toUnorientedDiagram → R)}
  {g : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D.toUnorientedDiagram → R)}

theorem AreChainHomotopic.refl : AreChainHomotopic R D D' φ φ := ⟨0, by simp⟩

theorem AreChainHomotopic.symm (h : AreChainHomotopic R D D' φ ψ) :
    AreChainHomotopic R D D' ψ φ := by
  obtain ⟨l, hl⟩ := h
  refine ⟨-l, ?_⟩
  rw [comp_neg, neg_comp, ← neg_sub φ ψ, hl]
  abel

theorem AreChainHomotopic.trans (h : AreChainHomotopic R D D' φ ψ)
    (h' : AreChainHomotopic R D D' ψ χ) : AreChainHomotopic R D D' φ χ := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨l + m, ?_⟩
  rw [comp_add, add_comp, ← sub_add_sub_cancel φ ψ χ, hl, hm]
  abel

theorem AreChainHomotopic.comp_left {D'' : LinkDiagram} (h : AreChainHomotopic R D D' φ ψ)
    {χ : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D''.toUnorientedDiagram → R)}
    (hχ : IsKhovanovChainMap R D' D'' 0 χ) :
    AreChainHomotopic R D D'' (χ ∘ₗ φ) (χ ∘ₗ ψ) := by
  obtain ⟨l, hl⟩ := h
  refine ⟨χ ∘ₗ l, ?_⟩
  rw [← comp_sub, hl, comp_add, ← comp_assoc, ← hχ.2, comp_assoc, comp_assoc]

theorem AreChainHomotopic.comp_right {D'' : LinkDiagram} (h : AreChainHomotopic R D D' φ ψ)
    {χ : (KhovanovGenerator D''.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.toUnorientedDiagram → R)}
    (hχ : IsKhovanovChainMap R D'' D 0 χ) :
    AreChainHomotopic R D'' D' (φ ∘ₗ χ) (ψ ∘ₗ χ) := by
  obtain ⟨l, hl⟩ := h
  refine ⟨l ∘ₗ χ, ?_⟩
  rw [← sub_comp, hl, add_comp, comp_assoc, comp_assoc, comp_assoc, hχ.2]

/-- A chain map that agrees with `f` on the image of `g`, where `g ∘ f` is homotopic to the
identity, is homotopic to `f`. -/
theorem areChainHomotopic_of_comp_right (hφ : IsKhovanovChainMap R D D' 0 φ)
    (hf : IsKhovanovChainMap R D D' 0 f)
    (hfg : ∀ w, φ (g w) = f (g w))
    (hgf : AreChainHomotopic R D D LinearMap.id (g ∘ₗ f)) :
    AreChainHomotopic R D D' φ f := by
  obtain ⟨k, hk⟩ := hgf
  refine ⟨(φ - f) ∘ₗ k, LinearMap.ext fun v => ?_⟩
  have h := congrArg (φ - f) (LinearMap.congr_fun hk v)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, comp_apply, id_apply, map_sub, map_add,
    hfg] at h ⊢
  rw [hφ.differential_apply, hf.differential_apply]
  linear_combination (norm := abel) h

/-- Homotopy inverse chain maps that extend a correspondence of chains, each landing in the part
on which the other one is prescribed. -/
structure IsExtensionPair
    (C : (KhovanovGenerator D.toUnorientedDiagram → R) →
      (KhovanovGenerator D'.toUnorientedDiagram → R) → Prop)
    (f : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R))
    (g : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.toUnorientedDiagram → R)) : Prop where
  isChainMap : IsKhovanovChainMap R D D' 0 f
  isChainMap_inv : IsKhovanovChainMap R D' D 0 g
  homotopic_left : AreChainHomotopic R D D LinearMap.id (g ∘ₗ f)
  homotopic_right : AreChainHomotopic R D' D' LinearMap.id (f ∘ₗ g)
  map_eq : ∀ v w, C v w → f v = w
  inv_eq : ∀ v w, C v w → g w = v
  exists_left : ∀ y, ∃ w, C (g y) w
  exists_right : ∀ v, ∃ x, C x (f v)

variable {C : (KhovanovGenerator D.toUnorientedDiagram → R) →
  (KhovanovGenerator D'.toUnorientedDiagram → R) → Prop}

/-- A chain map that extends the correspondence is homotopic to the one of an extension pair. -/
theorem IsExtensionPair.homotopic (h : IsExtensionPair C f g)
    (hφ : IsKhovanovChainMap R D D' 0 φ) (hC : ∀ v w, C v w → φ v = w) :
    AreChainHomotopic R D D' φ f :=
  areChainHomotopic_of_comp_right hφ h.isChainMap
    (fun y => by
      obtain ⟨w, hw⟩ := h.exists_left y
      rw [hC _ _ hw, h.map_eq _ _ hw])
    h.homotopic_left

/-- A chain map that inverts the correspondence is homotopic to the inverse of an extension
pair. -/
theorem IsExtensionPair.homotopic_inv (h : IsExtensionPair C f g)
    {ψ : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.toUnorientedDiagram → R)}
    (hψ : IsKhovanovChainMap R D' D 0 ψ) (hC : ∀ v w, C v w → ψ w = v) :
    AreChainHomotopic R D' D ψ g :=
  areChainHomotopic_of_comp_right hψ h.isChainMap_inv
    (fun v => by
      obtain ⟨x, hx⟩ := h.exists_right v
      rw [hC _ _ hx, h.inv_eq _ _ hx])
    h.homotopic_right

/-- A chain of one bidegree in the image of the differential is a boundary of that bidegree. -/
theorem mem_khovanovBoundaries_of_mem_range (hD : D.IsPlanar) {i j : ℤ}
    {w : KhovanovGenerator D.toUnorientedDiagram → R}
    (hw : w ∈ LinearMap.range (khovanovDifferential R D)) (hmem : w ∈ khovanovChains R D i j) :
    w ∈ khovanovBoundaries R D i j := by
  obtain ⟨x, rfl⟩ := hw
  set p : ℤ × ℤ := (i + D.numNegative, j - D.numPositive + 2 * D.numNegative) with hp
  rw [khovanovChains_eq_bracketChains] at hmem
  refine ⟨bidegreePart (p - (1, 0)) x, ?_, ?_⟩
  · rw [khovanovChains_eq_bracketChains]
    have hp' : (i - 1 + (D.numNegative : ℤ), j - D.numPositive + 2 * D.numNegative) =
        p - (1, 0) := by
      ext <;> simp [hp]
      omega
    rw [hp']
    exact bidegreePart_mem _ _
  · show bracketDifferential R D.toUnorientedDiagram 0 0 _ = _
    rw [← (raisesBidegree_bracketDifferential hD).bidegreePart_apply, sub_add_cancel]
    exact bidegreePart_of_mem hmem

/-- Homotopic maps send a cycle to homologous chains of every bidegree in which both lie. -/
theorem AreChainHomotopic.sub_mem_boundaries (h : AreChainHomotopic R D D' φ ψ)
    (hD' : D'.IsPlanar) {i j : ℤ} {z : KhovanovGenerator D.toUnorientedDiagram → R}
    (hz : khovanovDifferential R D z = 0) (hφz : φ z ∈ khovanovChains R D' i j)
    (hψz : ψ z ∈ khovanovChains R D' i j) :
    φ z - ψ z ∈ khovanovBoundaries R D' i j := by
  obtain ⟨l, hl⟩ := h
  refine mem_khovanovBoundaries_of_mem_range hD' ⟨l z, ?_⟩ (Submodule.sub_mem _ hφz hψz)
  have := LinearMap.congr_fun hl z
  simpa [hz] using this.symm

/-- A map of brackets that commutes with the differentials and shifts the bidegree by the
difference of the normalisations is a chain map of degree zero. -/
theorem isKhovanovChainMap_of_raisesBidegree {N : ℤ × ℤ} (hN : RaisesBidegree R φ N)
    (hN₁ : N.1 = (D'.numNegative : ℤ) - D.numNegative)
    (hN₂ : N.2 = 2 * ((D'.numNegative : ℤ) - D.numNegative) -
      ((D'.numPositive : ℤ) - D.numPositive))
    (hd : ∀ v, khovanovDifferential R D' (φ v) = φ (khovanovDifferential R D v)) :
    IsKhovanovChainMap R D D' 0 φ := by
  refine ⟨fun i j => ?_, LinearMap.ext hd⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, khovanovChains_eq_bracketChains] at hv
  rw [khovanovChains_eq_bracketChains]
  convert hN.map_mem hv using 2
  ext <;> simp <;> omega

/-- If `f` is injective of bidegree `N` and `f ∘ g` keeps the bidegree, then `g` lowers it by
`N`. -/
theorem RaisesBidegree.of_comp_injective {E E' : UnorientedDiagram} {N : ℤ × ℤ}
    {f : (KhovanovGenerator E → R) →ₗ[R] (KhovanovGenerator E' → R)}
    {g : (KhovanovGenerator E' → R) →ₗ[R] (KhovanovGenerator E → R)}
    (hf : RaisesBidegree R f N) (hinj : Function.Injective f)
    (hfg : RaisesBidegree R (f ∘ₗ g) 0) : RaisesBidegree R g (-N) := fun y => by
  set p : ℤ × ℤ := (y.bracketHeight, y.bracketDegree)
  suffices bidegreePart (p + -N) (g (Pi.single y 1)) = g (Pi.single y 1) from
    this ▸ bidegreePart_mem _ _
  refine hinj ?_
  rw [← hf.bidegreePart_apply, neg_add_cancel_right]
  have h := hfg y
  rw [add_zero] at h
  exact bidegreePart_of_mem h

end Canon.LinkHomology
