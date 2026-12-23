/-
The degree of a filling read from a piece.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Combination.SphereDegree
import Canon.Lemmas.TopologicalTheories.Rank.Interface

/-!
# Degrees of pieces

A piece of a filling that reaches the boundary over an open part of the sphere has there the
degree of the filling, times the sign with which the chains agree.

## Main results

* `FarTopology.Rank.eq_mul_of_agrees`.
-/

open CategoryTheory AlgebraicTopology Set Topology Knot
open TopManifold TopManifold.IsRhoInvariant
open Knot.CappedTube (Sphere₃)
open scoped Manifold

noncomputable section

namespace FarTopology.Rank

variable {K K₁ : Link (𝓡 3) Sphere₃ 1} {T : Tube K} {T₁ : Tube K₁} {W W₁ : Type}
  [TopologicalSpace W] [TopologicalSpace W₁] {i : C(T.ZeroSurgerySpace, W)}
  {i₁ : C(T₁.ZeroSurgerySpace, W₁)} {z : singularChain W 4} {z₁ : singularChain W₁ 4}
  {zS : singularChain Sphere₃ 3} {d d₁ s : ℤ}

/-- **The degree read from a piece.**  Let the piece `e` agree with the sign `s` and let its
boundary map be that of the filling over the open part `E` of the two exteriors, where the
outside of the interior of the piece has near `i` only the boundary.  Then the degree of the
filling is `s` times that of the piece. -/
theorem eq_mul_of_agrees (hS : Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) zS)
    [T2Space W] (hd : HasSphereDegree T zS i z d) (hd₁ : HasSphereDegree T₁ zS i₁ z₁ d₁)
    (hi : IsEmbedding i) (hib : range i = boundary 4 W) (hi₁ : Function.Injective i₁)
    (hib₁ : range i₁ ⊆ boundary 4 W₁) {e : C(W₁, W)} (he : IsPiece e) (hag : Agrees e s z₁ z)
    {E : Set Sphere₃} (hE : IsOpen E) (hne : E.Nonempty) (hEsub : E ⊆ openExterior T)
    (hEsub₁ : E ⊆ openExterior T₁) {V : Set W} (hV : IsOpen V)
    (hout : (e '' (boundary 4 W₁)ᶜ)ᶜ ∩ V ⊆ range i)
    (hEV : ∀ x : E, i (openSurgery T ⟨x, hEsub x.2⟩) ∈ V)
    (hcompat : ∀ x : E,
      i (openSurgery T ⟨x, hEsub x.2⟩) = e (i₁ (openSurgery T₁ ⟨x, hEsub₁ x.2⟩))) :
    d = s * d₁ := by
  obtain ⟨zM, hzM, hdzM, hdeg⟩ := hd
  obtain ⟨zM₁, hzM₁, hdzM₁, hdeg₁⟩ := hd₁
  obtain ⟨u, w, hu, hz⟩ := hag
  obtain ⟨x₀, hx₀⟩ := hne
  set Z : Set W := (e '' (boundary 4 W₁)ᶜ)ᶜ
  have hiZ : ∀ m, i m ∈ Z := fun m ⟨p, hp, hpm⟩ =>
    he.2.1 hp (hpm ▸ hib ▸ mem_range_self m)
  have heZ : ∀ m, e (i₁ m) ∈ Z := fun m ⟨p, hp, hpm⟩ =>
    hp ((he.1.injective hpm).symm ▸ hib₁ (mem_range_self m))
  let iZ : C(T.ZeroSurgerySpace, Z) := ⟨fun m => ⟨i m, hiZ m⟩, by fun_prop⟩
  let eZ : C(T₁.ZeroSurgerySpace, Z) := ⟨fun m => ⟨e (i₁ m), heZ m⟩, by fun_prop⟩
  let g : C(E, T.ZeroSurgerySpace) :=
    (openSurgery T).comp ⟨inclusion hEsub, continuous_inclusion _⟩
  let g₁ : C(E, T₁.ZeroSurgerySpace) :=
    (openSurgery T₁).comp ⟨inclusion hEsub₁, continuous_inclusion _⟩
  have hg : IsOpenEmbedding g := (isOpenEmbedding_openSurgery T).comp
    (IsOpenEmbedding.inclusion hEsub (hE.preimage continuous_subtype_val))
  have hg₁ : IsOpenEmbedding g₁ := (isOpenEmbedding_openSurgery T₁).comp
    (IsOpenEmbedding.inclusion hEsub₁ (hE.preimage continuous_subtype_val))
  have hgZ : IsOpenEmbedding (iZ.comp g) := by
    have hiZe : IsEmbedding iZ := hi.codRestrict Z hiZ
    refine .of_isEmbedding_isOpenMap (hiZe.comp hg.isEmbedding) fun U hU => ?_
    obtain ⟨O, hO, he'⟩ := hi.isInducing.isOpen_iff.1 (hg.isOpenMap U hU)
    have himg : (iZ.comp g) '' U = Subtype.val ⁻¹' (O ∩ V) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(Set.ext_iff.1 he' (g q)).2 ⟨q, hq, rfl⟩, hEV q⟩
      · rintro ⟨hpO, hpV⟩
        obtain ⟨m, hm⟩ := hout ⟨p.2, hpV⟩
        have hmO : i m ∈ O := by rw [hm]; exact hpO
        obtain ⟨q, hq, rfl⟩ := (Set.ext_iff.1 he' m).1 hmO
        exact ⟨q, hq, Subtype.ext hm⟩
    rw [himg]
    exact (hO.inter hV).preimage continuous_subtype_val
  have hzS := isLocalCycleAt_sphereCycle hS
  have hpid : ∀ {X : Type} [TopologicalSpace X] (c : singularChain X 3),
      singularChainPush 3 (ContinuousMap.id X) c = c := fun _ => Finsupp.mapDomain_id
  have hid : ∀ x : Sphere₃,
      HomologousRel {x}ᶜ (singularChainPush 3 (ContinuousMap.id Sphere₃) zS) ((1 : ℤ) • zS) :=
    fun x => by rw [hpid, one_smul]; exact HomologousRel.refl _ _
  -- the degree of a cycle of a zero surgery at a point of `E`, carried into `Z`
  have key : ∀ {K' : Link (𝓡 3) Sphere₃ 1} {T' : Tube K'} (hE' : E ⊆ openExterior T')
      (g' : C(E, T'.ZeroSurgerySpace))
      (_ : ∀ y : E, g' y = openSurgery T' ⟨y, hE' y.2⟩) (_ : IsOpenEmbedding g')
      {ζ : singularChain T'.ZeroSurgerySpace 3}
      (_ : singularChainBoundary T'.ZeroSurgerySpace 3 ζ = 0) {k : ℤ}
      (_ : ∀ y, HasLocalDegree zS (openSurgery T') ζ y k) (H : C(T'.ZeroSurgerySpace, Z))
      (_ : Function.Injective H) (_ : ∀ y : E, iZ (g y) = H (g' y)),
      HasLocalDegree zS (iZ.comp g) (singularChainPush 3 H ζ) ⟨x₀, hx₀⟩ k := by
    intro K' T' hE' g' hg' hgo ζ hζ k hk H hH hHg
    obtain ⟨k', hk'⟩ := HasLocalDegree.exists_of_boundary_mem isOrientation_sphere hzS hgo ζ
      (⟨x₀, hx₀⟩ : E) (by rw [hζ]; exact Submodule.zero_mem _)
    have h1 := hk'.map (g' := openSurgery T') (ContinuousMap.id _) Function.injective_id hE'
      (ContinuousMap.id _) Function.injective_id (fun y => (hg' y).symm) (hid _)
    rw [hpid, mul_one] at h1
    obtain rfl : k' = k :=
      h1.unique isOrientation_sphere hzS (isOpenEmbedding_openSurgery T') (hk _)
    have h2 := hk'.map (g' := iZ.comp g) (ContinuousMap.id _) Function.injective_id (mapsTo_id E) H
      hH hHg (hid _)
    rwa [mul_one] at h2
  have hA := key hEsub g (fun _ => rfl) hg hdzM hdeg iZ
    (fun a b h => hi.injective (congrArg Subtype.val h)) fun _ => rfl
  have hB := key hEsub₁ g₁ (fun _ => rfl) hg₁ hdzM₁ hdeg₁ eZ
    (fun a b h => hi₁ (he.1.injective (congrArg Subtype.val h))) fun y => Subtype.ext (hcompat y)
  let ι : C(Z, W) := (ContinuousMap.id W).restrict Z
  obtain ⟨u₀, rfl⟩ : ∃ u₀, singularChainPush 4 ι u₀ = u := hu
  have hdiff : singularChainBoundary Z 4 u₀ =
      singularChainPush 3 iZ zM - s • singularChainPush 3 eZ zM₁ := by
    refine singularChainPush_injective 3 (f := ι) Subtype.val_injective ?_
    rw [map_sub, map_zsmul, ← singularChainPush_comp, ← singularChainPush_comp,
      ← (singularChainBoundary_singularChainPush 4 ι u₀ : _ = singularChainPush 3 ι _),
      show ι.comp iZ = i from rfl,
      show ι.comp eZ = e.comp i₁ from rfl, singularChainPush_comp, hzM, hzM₁,
      ← (singularChainBoundary_singularChainPush 4 e z₁ : _ = singularChainPush 3 e _),
      ← map_zsmul (singularChainBoundary W 4), hz,
      map_add, map_add, singularChainBoundary_singularChainBoundary]
    show _ = singularChainBoundary W 4 (s • singularChainPush 4 e z₁) + _ + 0 - _
    abel
  have hC : HasLocalDegree zS (iZ.comp g) (singularChainPush 3 iZ zM) ⟨x₀, hx₀⟩ (s * d₁) :=
    (hB.zsmul s).congr ⟨u₀, 0, Submodule.zero_mem _, by rw [hdiff, sub_zero]⟩
  exact hA.unique isOrientation_sphere hzS hgZ hC

end FarTopology.Rank

end
