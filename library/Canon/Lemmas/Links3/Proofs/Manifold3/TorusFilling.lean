import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Capping
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SlopeFilling
import Canon.Lemmas.Torus.CircleCurve
import Canon.Manifold3.TorusFilling

/-!
# Fillings of torus ends are Dehn fillings

In the proofs about torsion a smooth oriented 3-manifold `M` is a `TorusFilling` of `E`, a
manifold with open torus ends, when it is covered by `E` and an open solid torus that meet in one
end of `E`, the solid torus less its core. The official notion `Manifold3.IsTorusFilling e p q M`
attaches a closed solid torus along an embedded torus, with a slope.

## Main results

* `exists_isTorusFilling`: every filling of an end is a Dehn filling, of the exterior of the open
  solid torus of radius one along its boundary torus, with the slope of the meridian.
* `isTorusFilling_endTorus_iff`: the Dehn fillings of `E`, less the open half of an end, along the
  torus of the end are the fillings of the end that extend its coordinates, for each slope.
* `exists_isSlopeStandard_iff`: they are the fillings of the end in integral coordinates.
-/

open Set Metric Topology SeibergWitten.TorsionSide

noncomputable section

namespace Published3.Links.TorusFilling

/-- A space covered by a closed piece and a solid torus that meet in the boundary torus is the
piece with the solid torus attached. -/
theorem nonempty_homeomorph_dehnFilling {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    {j : X → M} {g : Circle × closedBall (0 : ℂ) 1 → M} (hj : IsClosedEmbedding j)
    (hg : IsClosedEmbedding g) (hcov : range j ∪ range g = univ)
    (hmeet : ∀ x p, j x = g p → ‖(p.2 : ℂ)‖ = 1) (b : C(Circle × Circle, X))
    (hb : ∀ t, j (b t) = g (t.1, SolidTorusExtension.circleToDisc t.2)) :
    Nonempty (M ≃ₜ DehnFilling fun _ : Unit => b) := by
  let F : DehnFilling (fun _ : Unit => b) → M := Quot.lift
    (Sum.elim j fun p : Σ _ : Unit, Circle × closedBall (0 : ℂ) 1 => g p.2) (by
      rintro _ _ ⟨i, z, u, rfl, rfl⟩
      exact (hb (z, u)).symm)
  have hq : IsQuotientMap (F ∘ Quot.mk _) :=
    Manifold3.isQuotientMap_sumElim_sigma hj (fun _ : Unit => hg) (by rwa [iUnion_const])
  have hF : IsQuotientMap F := .of_comp continuous_quot_mk
    (isQuotientMap_quot_mk.continuous_iff.2 hq.continuous) hq
  have hi : Function.Injective F := by
    have key : ∀ x p, j x = g p → (Quot.mk _ (.inl x) : DehnFilling fun _ : Unit => b) =
        Quot.mk _ (.inr ⟨(), p⟩) := fun x ⟨z, w⟩ h => by
      obtain ⟨u, rfl⟩ : ∃ u, SolidTorusExtension.circleToDisc u = w :=
        ⟨⟨w, mem_sphere_zero_iff_norm.2 (hmeet _ _ h)⟩, rfl⟩
      obtain rfl := hj.injective (h.trans (hb (z, u)).symm)
      exact (Quot.sound ⟨(), z, u, rfl, rfl⟩).symm
    rintro ⟨x | ⟨⟨⟩, p⟩⟩ ⟨y | ⟨⟨⟩, q⟩⟩ h
    · exact congrArg _ (congrArg _ (hj.injective h))
    · exact key x q h
    · exact (key y p h.symm).symm
    · obtain rfl : p = q := hg.injective h
      rfl
  exact ⟨((Equiv.ofBijective F ⟨hi, hF.surjective⟩).toHomeomorphOfContinuousOpen hF.continuous
    fun U hU => hF.isOpen_preimage.1 (show IsOpen (F ⁻¹' (F '' U)) by
      rwa [preimage_image_eq _ hi])).symm⟩

variable {E M : TorusManifold}

/-- The filled manifold is the exterior `S` of the open solid torus of radius one with a solid
torus attached along `b`, when `b` has the boundary coordinates of the solid torus, up to a
homeomorphism of the torus that fixes the meridian. -/
theorem nonempty_homeomorph (f : TorusFilling E M) {S : Set E.carrier}
    (hS : ∀ x, x ∈ S ↔ f.incl x ∉ f.solidTorus '' {p | ‖p.2‖ < 1}) (b : C(Circle × Circle, S))
    (ψ : (Circle × Circle) ≃ₜ (Circle × Circle)) (hψ : ∀ u, ψ (1, u) = (1, u))
    (hb : ∀ t, f.incl (b t) = f.solidTorus ((ψ t).1, (ψ t).2)) :
    Nonempty (M.carrier ≃ₜ DehnFilling fun _ : Unit => b) := by
  obtain ⟨Ψ, hΨ, -⟩ := SolidTorusExtension.exists_homeomorph_extension
    ((Homeomorph.prodComm _ _).trans (ψ.trans (Homeomorph.prodComm _ _))) fun u => by simp [hψ]
  let g₀ : Circle × closedBall (0 : ℂ) 1 → M.carrier := fun p => f.solidTorus (p.1, p.2)
  have hg₀ : IsClosedEmbedding g₀ := Continuous.isClosedEmbedding (by fun_prop) fun p q h => by
    have h := f.isOpenEmbedding_solidTorus.injective h
    exact Prod.ext (congrArg (fun r => r.1) h) (Subtype.ext (congrArg (fun r => r.2) h))
  let Θ : (Circle × closedBall (0 : ℂ) 1) ≃ₜ (Circle × closedBall (0 : ℂ) 1) :=
    (Homeomorph.prodComm _ _).trans (Ψ.trans (Homeomorph.prodComm _ _))
  have hin : ∀ p : Circle × ℂ, p.2 ≠ 0 → f.solidTorus p ∈ range f.incl := fun p hp =>
    (f.image_compl_core.le ⟨p, hp, rfl⟩).1
  have hr : range (fun x : S => f.incl x) = (f.solidTorus '' {p | ‖p.2‖ < 1})ᶜ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      exact (hS x).1 x.2
    · obtain ⟨x, rfl⟩ : y ∈ range f.incl := (f.range_union.ge (mem_univ y)).elim id fun ⟨p, hp⟩ =>
        hp ▸ hin p fun h => hy ⟨p, by simp [h], hp⟩
      exact ⟨⟨x, (hS x).2 hy⟩, rfl⟩
  refine nonempty_homeomorph_dehnFilling (j := fun x : S => f.incl x) (g := g₀ ∘ Θ)
    ⟨f.isOpenEmbedding_incl.isEmbedding.comp .subtypeVal, ?_⟩ (hg₀.comp Θ.isClosedEmbedding) ?_
    (fun x p h => ?_) b fun t => (hb t).trans ?_
  · rw [hr]
    exact (f.isOpenEmbedding_solidTorus.isOpenMap _
      (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  · rw [hr, Θ.surjective.range_comp]
    refine eq_univ_of_forall fun y => or_iff_not_imp_left.2 fun hy => ?_
    obtain ⟨p, hp, rfl⟩ := notMem_compl_iff.1 hy
    exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩), rfl⟩
  · have h1 : ‖((Θ p).2 : ℂ)‖ = 1 := (mem_closedBall_zero_iff.1 (Θ p).2.2).antisymm
      (not_lt.1 fun hp => (hS x).1 x.2 ⟨_, hp, h.symm⟩)
    obtain ⟨t, ht⟩ := ψ.surjective ((Θ p).1, ⟨(Θ p).2, mem_sphere_zero_iff_norm.2 h1⟩)
    have e : Ψ (SolidTorusExtension.circleToDisc t.2, t.1) = Ψ (p.2, p.1) := by
      rw [hΨ]
      exact Prod.ext (Subtype.ext (congrArg (fun r => (r.2 : ℂ)) ht)) (congrArg (fun r => r.1) ht)
    exact (congrArg (fun r => ‖(r.1 : ℂ)‖) (Ψ.injective e)).symm.trans t.2.norm_coe
  · have e := hΨ t.2 t.1
    show _ = f.solidTorus ((Ψ (SolidTorusExtension.circleToDisc t.2, t.1)).2,
      ((Ψ (SolidTorusExtension.circleToDisc t.2, t.1)).1 : ℂ))
    rw [e]
    rfl

/-- **Every filling of an end is a Dehn filling**: a `TorusFilling` of `E` is the Dehn filling of
the exterior of its open solid torus of radius one, along the boundary torus in the coordinates of
the solid torus, whose meridian has the slope `0/1`. -/
theorem exists_isTorusFilling (f : TorusFilling E M) :
    ∃ e : Circle × Circle → {x // f.incl x ∉ f.solidTorus '' {p | ‖p.2‖ < 1}},
      (∀ t, f.incl (e t) = f.solidTorus (t.1, t.2)) ∧
        Manifold3.IsTorusFilling e 0 1 M.carrier := by
  have hin : ∀ t : Circle × Circle, f.solidTorus (t.1, t.2) ∈ range f.incl := fun t =>
    (f.image_compl_core.le ⟨(t.1, t.2), Circle.coe_ne_zero _, rfl⟩).1
  let b₀ : C(Circle × Circle, E.carrier) := liftThrough f.isOpenEmbedding_incl.isEmbedding
    ⟨fun t => f.solidTorus (t.1, t.2), by fun_prop⟩ hin
  have hb₀ : ∀ t, f.incl (b₀ t) = f.solidTorus (t.1, t.2) := fun t =>
    DFunLike.congr_fun (comp_liftThrough f.isOpenEmbedding_incl.isEmbedding _ hin) t
  let b : C(Circle × Circle, {x // f.incl x ∉ f.solidTorus '' {p | ‖p.2‖ < 1}}) :=
    ⟨fun t => ⟨b₀ t, fun ⟨p, hp, h⟩ => by
      rw [f.isOpenEmbedding_solidTorus.injective (h.trans (hb₀ t))] at hp
      exact hp.ne t.2.norm_coe⟩, b₀.continuous.subtype_mk _⟩
  have hbi : Function.Injective b := fun t t' h => by
    have h := f.isOpenEmbedding_solidTorus.injective
      ((hb₀ t).symm.trans ((congrArg (fun x => f.incl x.1) h).trans (hb₀ t')))
    exact Prod.ext (congrArg (fun r => r.1) h) (Subtype.ext (congrArg (fun r => r.2) h))
  refine ⟨b, hb₀, (b.continuous.isClosedEmbedding hbi).isEmbedding, .refl _, fun u => by simp, ?_⟩
  exact nonempty_homeomorph f (fun x => Iff.rfl) b (.refl _) (fun _ => rfl) hb₀

/-- A filling in changed coordinates of the filled end is a filling. -/
theorem exists_of_reparam {i : Fin E.numEnds} {φ : Fin E.numEnds → TorusDiffeomorph}
    (hφ : ∀ k ≠ i, ∀ q, φ k q = q) (f : TorusFilling (E.reparam φ) M) (hf : f.slot = i) :
    ∃ f' : TorusFilling E M, f'.slot = i ∧ f'.incl = f.incl ∧ f'.solidTorus = f.solidTorus := by
  refine ⟨
    { f with
      incl_torusEnd := fun k p => ?_
      range_inter := f.range_inter.trans (congrArg _ (Subset.antisymm ?_ ?_)) }, hf, rfl, rfl⟩
  · refine Eq.trans ?_ (f.incl_torusEnd k p)
    show _ = f.incl (E.torusEnd k.1 (φ k.1 p.1, p.2))
    rw [hφ k.1 (hf ▸ k.2)]
    rfl
  · rintro _ ⟨p, rfl⟩
    exact ⟨(φ f.slot p.1, p.2), rfl⟩
  · rintro _ ⟨p, rfl⟩
    refine ⟨((φ f.slot).symm p.1, p.2), ?_⟩
    show E.torusEnd f.slot (φ f.slot ((φ f.slot).symm p.1), p.2) = _
    rw [Diffeomorph.apply_symm_apply]

/-- The torus of an end, in the manifold less the open half of this end. -/
def endTorus (E : TorusManifold) (i : Fin E.numEnds) :
    C(Circle × Circle, ↥(E.torusEnd i '' {p | 0 < p.2})ᶜ) :=
  ⟨fun t => ⟨E.torusEnd i (t, 0), fun ⟨_, hp, h⟩ =>
    (congrArg (fun r => r.2) ((E.isOpenEmbedding_torusEnd i).injective h)).not_gt hp⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

section

variable {i : Fin E.numEnds} {f : TorusFilling E M} {φ : TorusDiffeomorph}
  (hf : ∀ x, f.incl (E.torusEnd i (φ x.1, x.2)) = f.solidTorus (coreCoordinates x))
include hf

/-- The open half of the filled end is the open solid torus of radius one less its core. -/
theorem mem_compl_halfEnd_iff (x : E.carrier) : x ∈ (E.torusEnd i '' {p | 0 < p.2})ᶜ ↔
    f.incl x ∉ f.solidTorus '' {p | ‖p.2‖ < 1} := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨⟨t, s⟩, hs, rfl⟩
    refine ⟨_, ?_, ((congrArg (fun r => f.incl (E.torusEnd i (r, s)))
      (φ.apply_symm_apply t)).symm.trans (hf (φ.symm t, s))).symm⟩
    exact (image_coreCoordinates_pos.le ⟨(φ.symm t, s), hs, rfl⟩).2
  · rintro ⟨p, hp, h⟩
    obtain ⟨p', hp', h'⟩ := f.image_compl_core.ge ⟨⟨x, h.symm⟩, p, rfl⟩
    obtain rfl := f.isOpenEmbedding_solidTorus.injective h'
    obtain ⟨y, hy, rfl⟩ := image_coreCoordinates_pos.ge ⟨hp', hp⟩
    exact ⟨(φ y.1, y.2), hy, f.isOpenEmbedding_incl.injective ((hf y).trans h)⟩

/-- The torus of the filled end is the boundary of the solid torus of radius one. -/
theorem incl_endTorus (t : Circle × Circle) :
    f.incl (endTorus E i (φ t)) = f.solidTorus (t.1, t.2) :=
  (hf (t, 0)).trans (congrArg f.solidTorus (by simp [coreCoordinates]))

end

/-- **Dehn fillings of an end in integral coordinates.** A Dehn filling of `E`, less the open half
of an end, along the torus of this end is a `TorusFilling` whose solid torus has the coordinates
of the end changed by an integral matrix. -/
theorem exists_of_isTorusFilling {i : Fin E.numEnds} {p q : ℤ} {N : Type*} [TopologicalSpace N]
    (h : Manifold3.IsTorusFilling (endTorus E i) p q N) :
    ∃ (M : TorusManifold) (f : TorusFilling E M) (r s : ℤ) (h : s * q - p * r = 1), f.slot = i ∧
      (∀ x, f.incl (E.torusEnd i (slopeDiffeomorph q p r s h x.1, x.2)) =
        f.solidTorus (coreCoordinates x)) ∧ Nonempty (N ≃ₜ M.carrier) := by
  obtain ⟨he, φ₀, hφ₀, ⟨e⟩⟩ := h
  obtain ⟨a, b, hab⟩ : IsCoprime p q := Torus.slopeMap_injective_iff.1 fun u v huv =>
    congrArg Prod.snd (φ₀.injective ((hφ₀ u).trans (huv.trans (hφ₀ v).symm)))
  let φ : TorusDiffeomorph := slopeDiffeomorph q p (-a) b (by linarith)
  have hφ : ∀ u, φ (1, u) = (u ^ p, u ^ q) := fun u =>
    show ((1 : Circle) ^ b * u ^ p, (1 : Circle) ^ (-a) * u ^ q) = _ by simp
  let Φ : Fin E.numEnds → TorusDiffeomorph :=
    Function.update (fun _ => Diffeomorph.refl _ _ _) i φ
  obtain ⟨M, T, d, hd⟩ := (E.reparam Φ).exists_drilling_end i
  obtain ⟨f, hslot, hincl, hsolid⟩ := exists_of_reparam
    (fun k hk t => by simp [Φ, Function.update_of_ne hk]) (d.filling (Drilling.refl T.tail)) hd
  have hf : ∀ x, f.incl (E.torusEnd i (φ x.1, x.2)) = f.solidTorus (coreCoordinates x) := by
    intro x
    have h := d.incl_torusEnd (Sum.inl 0) x
    rw [hd] at h
    rw [hincl, hsolid]
    refine (d.incl_step (Drilling.refl T.tail) _).trans (Eq.trans ?_ (h.trans
      ((Drilling.refl T.tail).incl_firstTube _).symm))
    show _ = d.incl (E.torusEnd i (Φ i x.1, x.2))
    simp only [Φ, Function.update_self]
  obtain ⟨e'⟩ := nonempty_homeomorph f (mem_compl_halfEnd_iff hf) ((endTorus E i).comp φ₀)
    (φ₀.trans φ.symm.toHomeomorph)
    (fun u => φ.injective ((φ.apply_symm_apply _).trans ((hφ₀ u).trans (hφ u).symm)))
    fun t => Eq.trans (congrArg (fun r => f.incl (endTorus E i r)) (φ.apply_symm_apply _).symm)
      (incl_endTorus hf (φ.symm (φ₀ t)))
  exact ⟨M, f, -a, b, by linarith, hslot, hf, ⟨e.trans e'.symm⟩⟩

/-- **The Dehn fillings of an end.** A space `N` is a Dehn filling with slope `p/q` of `E` less the
open half of an end, along the torus of this end, if and only if it is homeomorphic to some
`TorusFilling` of `E` at this end whose solid torus has the coordinates of the end, changed by a
diffeomorphism of the torus that takes the meridian to the curve `u ↦ (u ^ p, u ^ q)`. -/
theorem isTorusFilling_endTorus_iff (E : TorusManifold) (i : Fin E.numEnds) (p q : ℤ)
    (N : Type*) [TopologicalSpace N] :
    Manifold3.IsTorusFilling (endTorus E i) p q N ↔
      ∃ (M : TorusManifold) (f : TorusFilling E M) (φ : TorusDiffeomorph), f.slot = i ∧
        (∀ u, φ (1, u) = (u ^ p, u ^ q)) ∧
        (∀ x, f.incl (E.torusEnd i (φ x.1, x.2)) = f.solidTorus (coreCoordinates x)) ∧
        Nonempty (N ≃ₜ M.carrier) := by
  constructor
  · intro h
    obtain ⟨M, f, r, s, hrs, hslot, hf, e⟩ := exists_of_isTorusFilling h
    refine ⟨M, f, slopeDiffeomorph q p r s hrs, hslot, fun u => ?_, hf, e⟩
    show ((1 : Circle) ^ s * u ^ p, (1 : Circle) ^ r * u ^ q) = _
    simp
  · rintro ⟨M, f, φ, -, hφ, hf, ⟨e⟩⟩
    obtain ⟨e'⟩ := nonempty_homeomorph f (mem_compl_halfEnd_iff hf)
      ((endTorus E i).comp φ.toHomeomorph) (.refl _) (fun _ => rfl) (incl_endTorus hf)
    refine ⟨((endTorus E i).continuous.isClosedEmbedding fun t t' h => ?_).isEmbedding,
      φ.toHomeomorph, hφ, ⟨e.trans e'⟩⟩
    exact congrArg (fun r => r.1)
      ((E.isOpenEmbedding_torusEnd i).injective (congrArg Subtype.val h))

/-- **The fillings along a slope are the Dehn fillings**: the spaces homeomorphic to a filling of
an end in coordinates changed by an integral matrix are the Dehn fillings, with any slope, of `E`
less the open half of this end, along its torus. -/
theorem exists_isSlopeStandard_iff (E : TorusManifold) (i : Fin E.numEnds)
    (N : Type*) [TopologicalSpace N] :
    (∃ (M : TorusManifold) (f : TorusFilling E M), f.slot = i ∧ f.IsSlopeStandard ∧
      Nonempty (N ≃ₜ M.carrier)) ↔ ∃ p q, Manifold3.IsTorusFilling (endTorus E i) p q N := by
  constructor
  · rintro ⟨M, f, rfl, ⟨p, q, r, s, h, hf⟩, e⟩
    refine ⟨q, p, (isTorusFilling_endTorus_iff E f.slot q p N).2
      ⟨M, f, slopeDiffeomorph p q r s h, rfl, fun u => ?_, hf, e⟩⟩
    show ((1 : Circle) ^ s * u ^ q, (1 : Circle) ^ r * u ^ p) = _
    simp
  · rintro ⟨p, q, h⟩
    obtain ⟨M, f, r, s, hrs, rfl, hf, e⟩ := exists_of_isTorusFilling h
    exact ⟨M, f, rfl, ⟨q, p, r, s, hrs, hf⟩, e⟩

end Published3.Links.TorusFilling
