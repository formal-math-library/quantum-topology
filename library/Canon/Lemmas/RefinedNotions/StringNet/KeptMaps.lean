import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Local
import Canon.Lemmas.Published5.StringNet.DiscMove

/-!
# Automorphisms of a surface that keep a function of coloured graphs

## Main definitions

* `RefinedNotions.StringNet.Keeps`: a map of a surface is an automorphism that keeps a function.

## Main results

* `RefinedNotions.StringNet.Keeps.comp`, `of_comp_eq_id`: compositions and inverses.
* `RefinedNotions.StringNet.keeps_discMap`: moves of a disc keep local functions.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets Published5.StringNet
open scoped Manifold

universe w t v u n

variable {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {τ : SurfaceOrientation T} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {N : Type n} {F : ColouredGraph C τ univ → N} {φ ψ : T → T}

/-- The map `φ` of a surface is an automorphism, and every coloured graph has the same value under
`F` as its image. -/
def Keeps (F : ColouredGraph C τ univ → N) (φ : T → T) : Prop :=
  ∃ (e : T ≃ₜ T) (h : IsSurfaceAut τ e), ⇑e = φ ∧ ∀ G, F (mapGraph h (mapsTo_univ _ _) G) = F G

theorem keeps_id : Keeps F id :=
  ⟨_, .refl, rfl, fun _ => rfl⟩

theorem Keeps.comp (hφ : Keeps F φ) (hψ : Keeps F ψ) : Keeps F (φ ∘ ψ) := by
  obtain ⟨e, h, rfl, he⟩ := hφ
  obtain ⟨e', h', rfl, he'⟩ := hψ
  exact ⟨e'.trans e, h'.trans h, rfl, fun G => (he (mapGraph h' (mapsTo_univ _ _) G)).trans (he' G)⟩

/-- The inverse map keeps the function as well. -/
theorem Keeps.of_comp_eq_id (hφ : Keeps F φ) (h : φ ∘ ψ = id) : Keeps F ψ := by
  obtain ⟨e, h', rfl, he⟩ := hφ
  refine ⟨e.symm, h'.symm, funext fun x => e.symm_apply_eq.2 (congrFun h x).symm, fun G => ?_⟩
  rw [← he]
  refine congrArg F (colouredGraph_ext ?_)
  change mapData (e ∘ e.symm) G.toGraphData = G.toGraphData
  rw [e.self_comp_symm]
  rfl

/-- **A move of a disc keeps every local function.** -/
theorem keeps_discMap [Preadditive C] [PivotalCategoryB C] {k : Type w} [Field k] [Linear k C]
    [AddCommGroup N] [Module k N] (hC : IsUnitCentral C) {W : Set T} (hF : IsLocalIn k W F)
    {h : ℂ → T} (hd : IsEmbeddedDisc τ W h) {f : ℂ ≃ₜ ℂ} (hf : IsPlaneAut f) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ openUnitSquare) (hfix : ∀ x ∉ K, f x = x) :
    Keeps F (discMap h f) := by
  have := τ.t2Space
  obtain ⟨φ, hφ, hφe⟩ := exists_surfaceAut_discMap (hd.mono (subset_univ _)) hf
  refine ⟨φ, hφ, hφe, fun G => ?_⟩
  obtain ⟨B, hB, hBU, hKB, M, y, hy⟩ := exists_inner_value hd G hK hKU
  have hdB := isEmbeddedDisc_comp_affineEquiv hd B hB hBU
  have hBfix : ∀ x ∉ B '' openUnitSquare, f x = x := fun x hx => hfix x fun h => hx (hKB h)
  have hside : ∀ z ∈ frontier unitSquare, (B.symm ∘ f ∘ B) z = z := fun z hz => by
    rw [comp_apply, comp_apply, hBfix _ fun ⟨w, hw, e⟩ =>
      (frontier_unitSquare_subset hz).2 (B.injective e ▸ hw), B.symm_apply_apply]
  have hout : ∀ x ∉ (h ∘ B) '' openUnitSquare, φ x = x := fun x hx => by
    rw [hφe]
    by_cases hxh : x ∈ h '' unitSquare
    · obtain ⟨z, hz, rfl⟩ := hxh
      rw [discMap_apply hd _ hz, hBfix z fun ⟨w, hw, e⟩ => hx ⟨w, hw, congrArg h e⟩]
    · exact discMap_of_notMem hxh
  have hsq : (h ∘ B) '' openUnitSquare ⊆ (h ∘ B) '' unitSquare := image_mono openUnitSquare_subset
  have hc := isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hdB)
  refine (hF.eq_of_hasValue hdB hy (hasValue_mapData_of_squareChange hC G (hdB.mono (subset_univ _))
    (isSquareChange_conj hf B hBfix) hside φ.injective (fun z hz => ?_) _ rfl hy)
      (agreeOutside_mapData G hc.isClosed (fun x hx => hout x fun h => hx (hsq h))
        (mem_iff_of_fix φ.injective hout hsq))).symm
  rw [hφe, comp_apply, discMap_apply hd _ (openUnitSquare_subset (hBU ⟨z, hz, rfl⟩))]
  simp

end RefinedNotions.StringNet
