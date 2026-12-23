/-
The structure of a glued field from the classes on the pieces.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.TupleClass
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.ExteriorStep

/-!
# The structure of a glued field

Let a closed manifold be cut along seams into the exterior piece of a surgery and pieces whose
classes inject into those of the manifold modulo torsion, such as solid tori with cores of
infinite order.  Let a map of the Euler structures to a group, here first homology with its
torsion, read charges in meridians and be local.  Then it takes on two fields glued along necks
values which differ by the images of the differences of the classes of their pieces: on the
exterior piece by the charges, on the others because the difference is a class of the piece,
fixed by the degrees on the manifold.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.sub_eq_apply_fieldClass_sub_of_injective`: the change
  with a piece whose classes inject.
* `SeibergWitten.TorsionSide.TorusCut.Neck.sub_eq_sum_fieldClass_sub`: the difference.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter Function Module Manifold AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} [CompactSpace M.carrier] [ConnectedSpace M.carrier]
  {ι : Type} [Fintype ι] {P : ι → TorusManifold} {C : TorusCut M P}
  [∀ a, ConnectedSpace (P a).carrier]
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  {N : C.Neck d} {A : Type*} [AddCommGroup A]
  {D : SmoothEulerStructure (𝓡 3) M.carrier → A} {J : integralH1 M.carrier →+ A}
  {m : ∀ a, (P a).H} (hm : ∀ a, (P a).IsCentre (m a))
  {inclA : ∀ a, (P a).H →+ A}
  (hincl : ∀ a x, inclA a ((P a).classMap x) = J (integralH1.map (C.incl a) x))
  {k : ℕ} {bM : Basis (Fin k) ℤ M.H} (dM : M.Data bM) {π : A →+ M.H}
  (hπ : ∀ x, π (J x) = M.classMap x)
  (hrange : ∀ {Y : Type} [TopologicalSpace Y] (f : C(Y, M.carrier)), Topology.IsOpenEmbedding f →
    ∀ (K : Set M.carrier), IsClosed K → K ⊆ range f →
    ∀ (u u' : M.Field) (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
      (∀ q ∉ K, u q = u' q) → ∃ c, D (SmoothEulerStructure.mk u hu) -
        D (SmoothEulerStructure.mk u' hu') = J (integralH1.map f c))

include hm hincl hπ dM hrange

omit [ConnectedSpace M.carrier] in
/-- **The change with a piece whose classes inject.**  `hdeg` says that the winding classes take
on differences of `D` the differences of degrees. -/
theorem sub_eq_apply_fieldClass_sub_of_injective (h : C.IsMatched d r)
    (hdeg : ∀ {θ : M.carrier → ℂ} {α : A →+ ℤ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ →
      IsWindingHom θ (α.comp J) → ∀ (u u' : M.Field)
      (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier))
      (hu0 : ∀ x, u x ≠ 0)
      (hu' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) M.carrier))
      (hu'0 : ∀ x, u' x ≠ 0),
      IsTuraevClass.degree M.orientation N.isFrame θ u -
          IsTuraevClass.degree M.orientation N.isFrame θ u' =
        (α (D (SmoothEulerStructure.mk u (isRelativeVectorField_of_contMDiff hu hu0)) -
          D (SmoothEulerStructure.mk u' (isRelativeVectorField_of_contMDiff hu' hu'0))) : ℤ))
    {a : ι} (hinj : ∀ y, TorusManifold.mapH (C.incl a) y = 0 → y = 0)
    {w w' : ∀ a, (P a).Field} {v v' : M.Field} (hv : N.IsGluedField w v)
    (hv' : N.IsGluedField w' v') (heq : ∀ c, c ≠ a → w c = w' c) :
    D (SmoothEulerStructure.mk v hv.isRelative) - D (SmoothEulerStructure.mk v' hv'.isRelative) =
      inclA a ((d a).fieldClass (m a) (w a) - (d a).fieldClass (m a) (w' a)) := by
  classical
  obtain ⟨v₁, hv₁, hv₁e, hv₁m⟩ := hv.exists_normalised
  obtain ⟨v₁', hv₁', hv₁'e, hv₁'m⟩ := hv'.exists_normalised
  rw [← hv₁m, ← hv₁'m]
  set K : Set M.carrier := C.pushed d a '' {z | (d a).exhaustion z ≤ 1}
  have hKc : IsClosed K := (((d a).isCompact_le 1).image (C.pushed d a).continuous).isClosed
  have hKsub : K ⊆ range (C.incl a) := by
    rintro _ ⟨z, -, rfl⟩
    exact ⟨(d a).push z, rfl⟩
  have hKeq : ∀ q ∉ K, v₁ q = v₁' q := fun q hq => by
    refine (hv₁e q).trans (Eq.trans ?_ (hv₁'e q).symm)
    rw [hv.direction_eq_of_eq hv' q fun c z hcz hz => ?_]
    by_cases hc : c = a
    · subst hc
      exact absurd ⟨z, hz, hcz⟩ hq
    · exact heq c hc
  obtain ⟨c, hc⟩ := hrange (C.incl a) (C.isOpenEmbedding_incl a) K hKc hKsub v₁ v₁'
    hv₁.isRelative hv₁'.isRelative hKeq
  rw [hc, ← hincl]
  refine congrArg (inclA a) (sub_eq_zero.1 (hinj _ ?_))
  rw [map_sub, sub_eq_zero, TorusManifold.mapH_classMap]
  refine bM.ext_elem fun j => ?_
  set f : M.H →+ ℤ := (bM.coord j).toAddMonoidHom with hf
  have hα : IsWindingHom (dM.circleMap j) ((f.comp π).comp J) := by
    rw [show (f.comp π).comp J = f.comp M.classMap from
      AddMonoidHom.ext fun x => congrArg f (hπ x)]
    exact dM.isWindingHom_circleMap j
  have ho' : ∀ a z, (((N.isFrame_piece a).toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (P a).orientation.toFun z :=
    fun a z => (orientation_eq_of_det_frameMatrix_pos _ (d a).isFrame (N.isFrame_piece a)
      (by rw [N.det_frameMatrix]; exact zero_lt_one)).trans ((d a).orientation_eq z)
  have hval : ∀ {w₁ : ∀ a, (P a).Field} {u : M.Field}, N.IsGluedField w₁ u →
      IsTuraevClass.degree M.orientation N.isFrame (dM.circleMap j) u =
        f (∑ c, TorusManifold.mapH (C.incl c) ((d c).fieldClass (m c) (w₁ c))) +
          (f (∑ c, TorusManifold.mapH (C.incl c) (m c)) : ℝ) / 2 := fun {w₁ u} hu => by
    have hout : ∀ x, (∀ c, x ∉ range (C.pushed d c)) →
        ∀ᶠ y in 𝓝 x, direction N.isFrame u y 2 = 0 := fun x hx => by
      have hxU : x ∈ C.seamRegion d 1 := by_contra fun hn => by
        obtain ⟨c, z, hz⟩ := exists_pushed_eq_of_notMem hn
        exact hx c ⟨z, hz⟩
      exact eventually_of_mem ((IsMatched.isOpen_seamRegion 1).mem_nhds hxU) fun y hy =>
        (congrFun (hu.direction_seamRegion y hy) 2).trans
          (N.isRotatedFlatRegion.direction_two y hy)
    rw [TorusManifold.degree_eq_sum_fieldClass d N.isFrame N.orientation_eq N.isFrame_piece ho'
      (L := fun c => {z | (d c).exhaustion z ≤ 5 / 2}) (fun c => (d c).isCompact_le _)
      (fun c z hz => N.coeff_two_pieceFrame h c (not_le.1 hz))
      (fun c => (C.isLocalDiffeomorph_pushed d c).contMDiff) (C.isOpenEmbedding_pushed d)
      (C.preserves_pushed d) (C.disjoint_range_pushed d) hu.contMDiff hu.ne_zero isCompact_univ
      (fun x hx => absurd (mem_univ x) hx) hout hu.isEndField
      (fun c z => (hu.direction_pushed c z).symm) hm (dM.contMDiff_circleMap j)
      (α := f) (dM.isWindingHom_circleMap j)]
    simp only [C.mapH_pushed]
  have hw1 : ∀ c, c ≠ a → TorusManifold.mapH (C.incl c) ((d c).fieldClass (m c) (w c)) -
      TorusManifold.mapH (C.incl c) ((d c).fieldClass (m c) (w' c)) = 0 := fun c hc => by
    rw [heq c hc, sub_self]
  have key := hdeg (α := f.comp π) (dM.contMDiff_circleMap j) hα v₁ v₁' hv₁.contMDiff hv₁.ne_zero
    hv₁'.contMDiff hv₁'.ne_zero
  rw [hval hv₁, hval hv₁', add_sub_add_right_eq_sub, ← Int.cast_sub, ← map_sub,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single a (fun c _ hc => hw1 c hc)
      (fun ha => absurd (Finset.mem_univ a) ha), ← map_sub] at key
  have key' := (Int.cast_injective key).trans
    (congrArg f ((congrArg π hc).trans (hπ _)))
  exact key'.symm

variable {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M.carrier}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : Canon.SphereThree → M.carrier} {σ : Fin L.numComponents → ℝ × ℂ → M.carrier}
  {μ : Fin L.numComponents → A} {a₀ : ι}
  (hp : IsExteriorPiece L o σ (d a₀).frame (C.incl a₀)) (g : L.IsSurgeryGluing o τ ψ σ)
  {r₀ : Fin L.numComponents → ℝ}
  (hE : IsTubeEnds σ (d a₀).isFrame (C.incl a₀) (d a₀).exhaustion
    (direction (d a₀).isFrame (d a₀).endField) r₀)
  (hcharge : ∀ (G₁ G₂ : Canon.NonsingularVectorField 3 M.carrier)
    (k₁ k₂ : Fin L.numComponents → ℤ),
    L.HasCharge o τ ψ σ G₁ k₁ → L.HasCharge o τ ψ σ G₂ k₂ →
      ∃ m : Fin L.numComponents → ℤ, (∀ j, k₁ j = k₂ j + 2 * m j) ∧
        D (SmoothEulerStructure.mk G₁.toFun (isRelativeVectorField_nonsingular G₁)) -
          D (SmoothEulerStructure.mk G₂.toFun (isRelativeVectorField_nonsingular G₂)) =
            ∑ j, m j • μ j)
  (hlocal : ∀ (W K : Set M.carrier), IsOpen W → IsClosed K → K ⊆ W →
    ∀ {a a' b b' : (q : M.carrier) → TangentSpace (𝓡 3) q}
      (ha : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a)
      (ha' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a')
      (hb : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
      (hb' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b'),
      (∀ q ∉ K, a q = a' q) → (∀ q ∉ K, b q = b' q) → EqOn a b W → EqOn a' b' W →
        D (SmoothEulerStructure.mk a ha) - D (SmoothEulerStructure.mk a' ha') =
          D (SmoothEulerStructure.mk b hb) - D (SmoothEulerStructure.mk b' hb'))
  {κ : integralH1 (P a₀).carrier →+ Fin L.numComponents → ℤ} (hκb : Bijective κ)
  (hκ : ∀ (δ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hl : ∀ i, Canon.AreDisjointLoops δ (L.curve i))
    (γ : C(stdSimplex ℝ (Fin 2), (P a₀).carrier)),
    (∀ s, C.incl a₀ (γ s) = ψ (Canon.toSphereThree (δ (s.1 1)))) →
      ∀ i, κ (cycleClass ℤ (singularChainComplexB ℤ (P a₀).carrier) 1
        (singularChainComplexB.ofSimplex ℤ 1 γ)) i = Canon.linkingNumber (hl i))
  (hμ : ∀ x, J (integralH1.map (C.incl a₀) x) = ∑ i, κ x i • μ i)
  (hinj : ∀ a, a ≠ a₀ → ∀ y, TorusManifold.mapH (C.incl a) y = 0 → y = 0)

include hp g hE hcharge hlocal hκb hκ hμ hinj

/-- **The structures of two glued fields** differ by the images of the differences of the classes
on the pieces. -/
theorem sub_eq_sum_fieldClass_sub (h : C.IsMatched d r) {w w' : ∀ a, (P a).Field} {v v' : M.Field}
    (hv : N.IsGluedField w v) (hv' : N.IsGluedField w' v') :
    D (SmoothEulerStructure.mk v hv.isRelative) - D (SmoothEulerStructure.mk v' hv'.isRelative) =
      ∑ a, inclA a ((d a).fieldClass (m a) (w a) - (d a).fieldClass (m a) (w' a)) := by
  simp only [map_sub]
  refine sub_eq_sum_of_update h D (fun a w => inclA a ((d a).fieldClass (m a) w)) ?_ hv hv'
  intro a w w' v v' hv hv' heq
  rw [← map_sub]
  by_cases ha : a = a₀
  · subst ha
    exact sub_eq_apply_fieldClass_sub_of_exterior h hp g hE hcharge hlocal hκb hκ hμ (hm a)
      (hincl a) hv hv' heq
  · refine sub_eq_apply_fieldClass_sub_of_injective hm hincl dM hπ hrange h
      (fun {θ α} hθ hα u u' hu hu0 hu' hu'0 => ?_) (hinj a ha) hv hv' heq
    let : MeasurableSpace M.carrier := borel _
    have : BorelSpace M.carrier := ⟨rfl⟩
    let : MeasurableSpace (P a₀).carrier := borel _
    have : BorelSpace (P a₀).carrier := ⟨rfl⟩
    exact hE.degree_sub_eq_apply_sub hp g hcharge hκ (C.incl a₀).continuous hμ
      (P a₀).orientation (d a₀).orientation_eq M.orientation (C.preserves_incl a₀) N.isFrame
      N.orientation_eq hθ hα hu hu0 _ hu' hu'0 _

end SeibergWitten.TorsionSide.TorusCut.Neck

end
