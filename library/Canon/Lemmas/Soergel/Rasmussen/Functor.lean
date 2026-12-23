import Canon.Lemmas.Soergel.Rasmussen.HomologyPlus

/-!
# Functoriality of the deformed Koszul complex

A homomorphism of bimodules commutes with the Koszul differential of Hochschild homology and
with the exterior multiplication by the operators `π_i`, both being built from the bimodule
structure. So a chain map between two balanced complexes of bimodules induces a map between the
homologies of their Koszul differentials that commutes with the induced differentials
`differentialN` and preserves the filtrations, and a homotopy induces a homotopy of the same
kind. Homotopy equivalent complexes of bimodules therefore have filtered homotopy equivalent
complexes `(HomologyPlus, differentialN, filtrationN)`.

* `Soergel.BimoduleComplex.HomotopyEquivalent.exists_filtered_homotopyEquiv`: the filtered
  homotopy equivalence.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M M' : BimoduleComplex k n}

/-- A homomorphism of bimodules, applied to every member of a Koszul chain, carries cycles to
cycles and boundaries to boundaries. -/
theorem IsHom.isPlusMap_compLeft {e : ℤ} {f : M.carrier →ₗ[k] M'.carrier} (hf : M.IsHom M' e f) :
    IsPlusMap (M := M) (M' := M') (f.compLeft (Finset (Fin n))) :=
  isPlusMap_of_comm fun g => hochschildDiff_compLeft hf g

/-- A homomorphism of bimodules commutes with the exterior multiplication by the operators
`π_i`. -/
theorem IsHom.dMinus_compLeft {e : ℤ} {f : M.carrier →ₗ[k] M'.carrier} (hf : M.IsHom M' e f)
    (N : ℕ) (g : Finset (Fin n) → M.carrier) :
    M'.dMinus N (f.compLeft (Finset (Fin n)) g) = f.compLeft (Finset (Fin n)) (M.dMinus N g) :=
  koszulWedge_compLeft_of_comm (M.arcOp N) (M'.arcOp N) f
    (fun i v => LinearMap.congr_fun (hf.comp_arcOp N i) v) g

/-- A homomorphism of bimodules of homological degree `e` shifts the total degree of a Koszul
chain by `e` and preserves the weight and the filtration. -/
theorem IsHom.compLeft_mem_chainPiece {e : ℤ} {f : M.carrier →ₗ[k] M'.carrier}
    (hf : M.IsHom M' e f) (N : ℕ) {t u q : ℤ} {g : Finset (Fin n) → M.carrier}
    (hg : g ∈ M.chainPiece N t u q) :
    f.compLeft (Finset (Fin n)) g ∈ M'.chainPiece N (t + e) u q := by
  intro I
  rw [LinearMap.compLeft_apply, Function.comp_apply]
  constructor
  · have h1 := hf.2.2 _ _ _ (hg I).1
    rwa [show t - (I.card : ℤ) + e = t + e - (I.card : ℤ) from sub_add_eq_add_sub _ _ _] at h1
  · intro hI
    rw [(hg I).2 hI, map_zero]

/-- A chain map commutes with the signed differentials on Koszul chains. -/
theorem vertSigned_compLeft {f : M.carrier →ₗ[k] M'.carrier} (hfd : f ∘ₗ M.d = M'.d ∘ₗ f)
    (g : Finset (Fin n) → M.carrier) :
    M'.vertSigned (f.compLeft (Finset (Fin n)) g) =
      f.compLeft (Finset (Fin n)) (M.vertSigned g) := by
  funext I
  have h := LinearMap.congr_fun hfd (g I)
  simp only [LinearMap.comp_apply] at h
  rw [vertSigned_apply, LinearMap.compLeft_apply, Function.comp_apply, LinearMap.compLeft_apply,
    Function.comp_apply, vertSigned_apply, map_zsmul, h]

/-- A chain map of bimodules commutes with the operators `dTotal`. -/
theorem IsHom.dTotal_compLeft {e : ℤ} {f : M.carrier →ₗ[k] M'.carrier} (hf : M.IsHom M' e f)
    (hfd : f ∘ₗ M.d = M'.d ∘ₗ f) (N : ℕ) (g : Finset (Fin n) → M.carrier) :
    f.compLeft (Finset (Fin n)) (M.dTotal N g) = M'.dTotal N (f.compLeft (Finset (Fin n)) g) := by
  rw [dTotal, dTotal, LinearMap.add_apply, LinearMap.add_apply, map_add, hf.dMinus_compLeft,
    vertSigned_compLeft hfd]

/-- The operator on Koszul chains of an endomorphism `h` of `M` with the sign `(-1)^|I|` at the
set `I`. -/
def twistCompLeft (M : BimoduleComplex k n) (h : M.carrier →ₗ[k] M.carrier) :
    (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier) :=
  koszulTwist k n M.carrier ∘ₗ h.compLeft (Finset (Fin n))

/-- The signed operator of a homomorphism of bimodules anticommutes with the Koszul
differential. -/
theorem IsHom.isPlusMap_twistCompLeft {e : ℤ} {h : M.carrier →ₗ[k] M.carrier}
    (hh : M.IsHom M e h) : IsPlusMap (M := M) (M' := M) (M.twistCompLeft h) := by
  refine isPlusMap_of_anticomm fun g => ?_
  rw [twistCompLeft, LinearMap.comp_apply, LinearMap.comp_apply, hochschildDiff_eq,
    koszulDiff_koszulTwist, ← hochschildDiff_eq, hochschildDiff_compLeft hh, neg_add_cancel]

/-- The signed operator of a homomorphism of bimodules of homological degree `e` shifts the
total degree by `e` and preserves the weight and the filtration. -/
theorem IsHom.twistCompLeft_mem_chainPiece {e : ℤ} {h : M.carrier →ₗ[k] M.carrier}
    (hh : M.IsHom M e h) (N : ℕ) {t u q : ℤ} {g : Finset (Fin n) → M.carrier}
    (hg : g ∈ M.chainPiece N t u q) : M.twistCompLeft h g ∈ M.chainPiece N (t + e) u q := by
  intro I
  have h1 := hh.compLeft_mem_chainPiece N hg I
  rw [twistCompLeft, LinearMap.comp_apply, koszulTwist_apply]
  refine ⟨Submodule.smul_of_tower_mem _ _ h1.1, fun hI => ?_⟩
  rw [h1.2 hI, smul_zero]

/-- The anticommutator of `dTotal` with the signed operator of a homomorphism `h` of bimodules
is the operator of `d ∘ h + h ∘ d`. -/
theorem IsHom.dTotal_twistCompLeft {e : ℤ} {h : M.carrier →ₗ[k] M.carrier} (hh : M.IsHom M e h)
    (N : ℕ) (g : Finset (Fin n) → M.carrier) :
    M.dTotal N (M.twistCompLeft h g) + M.twistCompLeft h (M.dTotal N g) =
      (M.d ∘ₗ h + h ∘ₗ M.d).compLeft (Finset (Fin n)) g := by
  have h1 : M.dMinus N (M.twistCompLeft h g) + M.twistCompLeft h (M.dMinus N g) = 0 := by
    rw [twistCompLeft, LinearMap.comp_apply, LinearMap.comp_apply, dMinus,
      koszulWedge_koszulTwist, ← dMinus, hh.dMinus_compLeft, neg_add_cancel]
  have h2 : M.vertSigned (M.twistCompLeft h g) + M.twistCompLeft h (M.vertSigned g) =
      (M.d ∘ₗ h + h ∘ₗ M.d).compLeft (Finset (Fin n)) g := by
    funext I
    simp only [Pi.add_apply, vertSigned_apply, twistCompLeft, LinearMap.comp_apply,
      koszulTwist_apply, LinearMap.compLeft_apply, Function.comp_apply, map_zsmul, smul_smul,
      LinearMap.add_apply]
    have hs : ((-1 : ℤ) ^ I.card) * ((-1 : ℤ) ^ I.card) = 1 := by
      rw [← mul_pow]
      simp
    rw [hs, one_smul, one_smul]
  rw [dTotal, LinearMap.add_apply, LinearMap.add_apply, map_add, ← h2]
  calc _ = (M.dMinus N (M.twistCompLeft h g) + M.twistCompLeft h (M.dMinus N g)) +
        (M.vertSigned (M.twistCompLeft h g) + M.twistCompLeft h (M.vertSigned g)) := by abel
    _ = _ := by rw [h1, zero_add]

/-- Homotopy equivalent balanced complexes of bimodules have filtered homotopy equivalent
deformed Koszul complexes: there are maps `F`, `G` between the homologies of the Koszul
differentials that commute with the induced differentials and preserve the filtrations, and
maps `H`, `H'` that lower the total degree by one and preserve the weight and the filtration,
with `G F - 1 = d H + H d` and `F G - 1 = d H' + H' d`. -/
theorem HomotopyEquivalent.exists_filtered_homotopyEquiv (e : M.HomotopyEquivalent M') (N : ℕ)
    (hM : M.IsBalanced N) (hM' : M'.IsBalanced N) :
    ∃ (F : M.HomologyPlus →ₗ[k] M'.HomologyPlus) (G : M'.HomologyPlus →ₗ[k] M.HomologyPlus)
      (H : M.HomologyPlus →ₗ[k] M.HomologyPlus) (H' : M'.HomologyPlus →ₗ[k] M'.HomologyPlus),
      F ∘ₗ M.differentialN N hM = M'.differentialN N hM' ∘ₗ F ∧
      G ∘ₗ M'.differentialN N hM' = M.differentialN N hM ∘ₗ G ∧
      (∀ t u q : ℤ, (M.filtrationN N t u q).map F ≤ M'.filtrationN N t u q) ∧
      (∀ t u q : ℤ, (M'.filtrationN N t u q).map G ≤ M.filtrationN N t u q) ∧
      (∀ t u q : ℤ, (M.filtrationN N t u q).map H ≤ M.filtrationN N (t - 1) u q) ∧
      (∀ t u q : ℤ, (M'.filtrationN N t u q).map H' ≤ M'.filtrationN N (t - 1) u q) ∧
      G ∘ₗ F - LinearMap.id = M.differentialN N hM ∘ₗ H + H ∘ₗ M.differentialN N hM ∧
      F ∘ₗ G - LinearMap.id = M'.differentialN N hM' ∘ₗ H' + H' ∘ₗ M'.differentialN N hM' := by
  by_contra hG
  obtain ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', hgf, hfg⟩ := e
  refine hG ⟨HomologyPlus.map _ hf.isPlusMap_compLeft, HomologyPlus.map _ hg.isPlusMap_compLeft,
    HomologyPlus.map _ hh.isPlusMap_twistCompLeft, HomologyPlus.map _ hh'.isPlusMap_twistCompLeft,
    HomologyPlus.map_comp_differentialN _ _ hM hM' (hf.dTotal_compLeft hfd N),
    HomologyPlus.map_comp_differentialN _ _ hM' hM (hg.dTotal_compLeft hgd N),
    fun t u q => HomologyPlus.map_filtrationN_le _ _ fun x hx => by
      simpa using hf.compLeft_mem_chainPiece N hx,
    fun t u q => HomologyPlus.map_filtrationN_le _ _ fun x hx => by
      simpa using hg.compLeft_mem_chainPiece N hx,
    fun t u q => HomologyPlus.map_filtrationN_le _ _ fun x hx =>
      hh.twistCompLeft_mem_chainPiece N hx,
    fun t u q => HomologyPlus.map_filtrationN_le _ _ fun x hx =>
      hh'.twistCompLeft_mem_chainPiece N hx, ?_, ?_⟩
  · rw [differentialN, ← HomologyPlus.map_comp, ← HomologyPlus.map_comp, ← HomologyPlus.map_comp,
      ← HomologyPlus.map_add, ← HomologyPlus.map_id, ← HomologyPlus.map_sub]
    refine HomologyPlus.map_congr _ _ fun x => ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hh.dTotal_twistCompLeft N x, ← hgf]
    rfl
  · rw [differentialN, ← HomologyPlus.map_comp, ← HomologyPlus.map_comp, ← HomologyPlus.map_comp,
      ← HomologyPlus.map_add, ← HomologyPlus.map_id, ← HomologyPlus.map_sub]
    refine HomologyPlus.map_congr _ _ fun x => ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hh'.dTotal_twistCompLeft N x, ← hfg]
    rfl

end BimoduleComplex

end Soergel
