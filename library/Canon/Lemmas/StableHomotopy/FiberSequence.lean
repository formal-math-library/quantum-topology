import Canon.Lemmas.StableHomotopy.Fiber
import Canon.Lemmas.StableHomotopy.LoopShift

/-!
# The long exact sequence of the homotopy fibre of a map of spectra

For a map of spectra `f : X → Y` with homotopy fibre `fiber f`, the sequence of homotopy groups

`π_n (ΩX) → π_n (ΩY) → π_n (fiber f) → π_n X → π_n Y`

is exact at the three middle terms.  With the isomorphisms `π_n (ΩZ) ≃ π_{n+1} (Z)` this is the
long exact sequence

`⋯ → π_{n+1} X → π_{n+1} Y → π_n (fiber f) → π_n X → π_n Y → ⋯`.

Hence a map of spectra is a weak equivalence if and only if all the homotopy groups of its
homotopy fibre are trivial.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace SequentialSpectrum

section Levelwise

variable {A B C : SequentialSpectrum.{u}} (a : A ⟶ B) (b : B ⟶ C)

/-- If the composite of two maps of spectra is trivial on the homotopy groups of all levels,
then it is trivial on the homotopy groups of the spectra. -/
theorem homotopyGroupMap_comp_eq_one
    (h : ∀ (k m : ℕ) [Nonempty (Fin m)] (x : HomotopyGroup (Fin m) (A.space k) (A.base k)),
      b.mapHomotopyGroup k m (a.mapHomotopyGroup k m x) = 1)
    (n : ℤ) (z : A.homotopyGroup n) : b.homotopyGroupMap n (a.homotopyGroupMap n z) = 1 := by
  obtain ⟨j, x, rfl⟩ := exists_homotopyGroupOf n z
  rw [Hom.homotopyGroupMap_of, Hom.homotopyGroupMap_of, h, map_one]

/-- If two maps of spectra are exact on the homotopy groups of all levels, then they are exact on
the homotopy groups of the spectra: the homotopy groups of spectra are colimits along the
suspension homomorphisms, with which the induced homomorphisms commute. -/
theorem exists_homotopyGroupMap_eq
    (h : ∀ (k m : ℕ) [Nonempty (Fin m)] (y : HomotopyGroup (Fin m) (B.space k) (B.base k)),
      b.mapHomotopyGroup k m y = 1 → ∃ x, a.mapHomotopyGroup k m x = y)
    (n : ℤ) (w : B.homotopyGroup n) (hw : b.homotopyGroupMap n w = 1) :
    ∃ z, a.homotopyGroupMap n z = w := by
  obtain ⟨j, y, rfl⟩ := exists_homotopyGroupOf n w
  rw [Hom.homotopyGroupMap_of, homotopyGroupOf_eq_one_iff] at hw
  obtain ⟨l, hl, e⟩ := hw
  rw [← b.mapHomotopyGroup_bonding] at e
  obtain ⟨x, hx⟩ := h _ _ _ e
  exact ⟨A.homotopyGroupOf n l x, by rw [Hom.homotopyGroupMap_of, hx, homotopyGroupOf_bonding]⟩

end Levelwise

variable {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y)

section Level

variable (k m : ℕ) [Nonempty (Fin m)]

/-- On the homotopy groups of a level, the projection of the homotopy fibre followed by the map
is trivial. -/
theorem mapHomotopyGroup_fiberProj_comp
    (z : HomotopyGroup (Fin m) ((fiber f).space k) ((fiber f).base k)) :
    f.mapHomotopyGroup k m ((fiberProj f).mapHomotopyGroup k m z) = 1 := by
  induction z using Quotient.inductionOn with
  | _ δ =>
    have H : GenLoop.Homotopic (f.mapLoop k ((fiberProj f).mapLoop k δ)) GenLoop.const :=
      ⟨ContinuousMap.MappingFiber.projHomotopy (Hom.app f k) (f.app_base k) δ⟩
    exact (Quotient.sound H).trans HomotopyGroup.one_def.symm

/-- On the homotopy groups of a level, an element of the source of a map of spectra with trivial
image comes from the homotopy fibre. -/
theorem exists_mapHomotopyGroup_fiberProj_eq
    (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) (hx : f.mapHomotopyGroup k m x = 1) :
    ∃ z, (fiberProj f).mapHomotopyGroup k m z = x := by
  induction x using Quotient.inductionOn with
  | _ γ =>
    obtain ⟨H⟩ : GenLoop.Homotopic (f.mapLoop k γ) GenLoop.const :=
      Quotient.exact (hx.trans HomotopyGroup.one_def)
    exact ⟨⟦ContinuousMap.MappingFiber.liftGenLoop (Hom.app f k) (f.app_base k) γ H⟧,
      congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)⟩

/-- On the homotopy groups of a level, the inclusion of the loops in the homotopy fibre followed
by the projection is trivial. -/
theorem mapHomotopyGroup_fiberIncl_comp
    (w : HomotopyGroup (Fin m) (Y.loop.space k) (Y.loop.base k)) :
    (fiberProj f).mapHomotopyGroup k m ((fiberIncl f).mapHomotopyGroup k m w) = 1 := by
  induction w using Quotient.inductionOn with
  | _ ω =>
    exact (congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)).trans HomotopyGroup.one_def.symm

/-- On the homotopy groups of a level, an element of the homotopy fibre with trivial projection
comes from the loops of the target. -/
theorem exists_mapHomotopyGroup_fiberIncl_eq
    (z : HomotopyGroup (Fin m) ((fiber f).space k) ((fiber f).base k))
    (hz : (fiberProj f).mapHomotopyGroup k m z = 1) :
    ∃ w, (fiberIncl f).mapHomotopyGroup k m w = z := by
  induction z using Quotient.inductionOn with
  | _ δ =>
    obtain ⟨K⟩ : GenLoop.Homotopic ((fiberProj f).mapLoop k δ) GenLoop.const :=
      Quotient.exact (hz.trans HomotopyGroup.one_def)
    have H : GenLoop.Homotopic δ ((fiberIncl f).mapLoop k
        (ContinuousMap.MappingFiber.loopOfNullHomotopy (Hom.app f k) (f.app_base k) δ K)) :=
      ⟨ContinuousMap.MappingFiber.homotopyToLoop (Hom.app f k) (f.app_base k) δ K⟩
    exact ⟨⟦ContinuousMap.MappingFiber.loopOfNullHomotopy (Hom.app f k) (f.app_base k) δ K⟧,
      (Quotient.sound H).symm⟩

/-- On the homotopy groups of a level, the map of loop spectra followed by the inclusion of the
loops in the homotopy fibre is trivial. -/
theorem mapHomotopyGroup_loopMap_comp
    (v : HomotopyGroup (Fin m) (X.loop.space k) (X.loop.base k)) :
    (fiberIncl f).mapHomotopyGroup k m ((loopMap f).mapHomotopyGroup k m v) = 1 := by
  induction v using Quotient.inductionOn with
  | _ κ =>
    have H : GenLoop.Homotopic ((fiberIncl f).mapLoop k ((loopMap f).mapLoop k κ))
        GenLoop.const :=
      ⟨ContinuousMap.MappingFiber.ofLoopMapHomotopy (Hom.app f k) (f.app_base k)
        (Hom.app (loopMap f) k) (fun _ _ => rfl) κ⟩
    exact (Quotient.sound H).trans HomotopyGroup.one_def.symm

/-- On the homotopy groups of a level, an element of the loops of the target with trivial image
in the homotopy fibre comes from the loops of the source. -/
theorem exists_mapHomotopyGroup_loopMap_eq
    (w : HomotopyGroup (Fin m) (Y.loop.space k) (Y.loop.base k))
    (hw : (fiberIncl f).mapHomotopyGroup k m w = 1) :
    ∃ v, (loopMap f).mapHomotopyGroup k m v = w := by
  induction w using Quotient.inductionOn with
  | _ ω =>
    obtain ⟨L⟩ : GenLoop.Homotopic ((fiberIncl f).mapLoop k ω) GenLoop.const :=
      Quotient.exact (hw.trans HomotopyGroup.one_def)
    have H : GenLoop.Homotopic ((loopMap f).mapLoop k
        (ContinuousMap.MappingFiber.loopOfFiberNullHomotopy (Hom.app f k) (f.app_base k) ω L))
        ω :=
      ⟨ContinuousMap.MappingFiber.loopMapHomotopy (Hom.app f k) (f.app_base k)
        (Hom.app (loopMap f) k) (fun _ _ => rfl) ω L⟩
    exact ⟨⟦ContinuousMap.MappingFiber.loopOfFiberNullHomotopy (Hom.app f k) (f.app_base k)
        ω L⟧, Quotient.sound H⟩

end Level

variable (n : ℤ)

/-- The projection of the homotopy fibre followed by the map is trivial on homotopy groups. -/
theorem homotopyGroupMap_fiberProj_comp (z : (fiber f).homotopyGroup n) :
    f.homotopyGroupMap n ((fiberProj f).homotopyGroupMap n z) = 1 :=
  homotopyGroupMap_comp_eq_one (fiberProj f) f (fun k m _ => mapHomotopyGroup_fiberProj_comp f k m)
    n z

/-- Exactness at `π_n X`: an element of `π_n X` with trivial image in `π_n Y` comes from the
homotopy fibre. -/
theorem exists_homotopyGroupMap_fiberProj_eq (x : X.homotopyGroup n)
    (hx : f.homotopyGroupMap n x = 1) : ∃ z, (fiberProj f).homotopyGroupMap n z = x :=
  exists_homotopyGroupMap_eq (fiberProj f) f
    (fun k m _ => exists_mapHomotopyGroup_fiberProj_eq f k m) n x hx

/-- The inclusion of the loops in the homotopy fibre followed by the projection is trivial on
homotopy groups. -/
theorem homotopyGroupMap_fiberIncl_comp (w : Y.loop.homotopyGroup n) :
    (fiberProj f).homotopyGroupMap n ((fiberIncl f).homotopyGroupMap n w) = 1 :=
  homotopyGroupMap_comp_eq_one (fiberIncl f) (fiberProj f)
    (fun k m _ => mapHomotopyGroup_fiberIncl_comp f k m) n w

/-- Exactness at `π_n (fiber f)`: an element of the homotopy group of the homotopy fibre with
trivial projection comes from the loops of the target. -/
theorem exists_homotopyGroupMap_fiberIncl_eq (z : (fiber f).homotopyGroup n)
    (hz : (fiberProj f).homotopyGroupMap n z = 1) : ∃ w, (fiberIncl f).homotopyGroupMap n w = z :=
  exists_homotopyGroupMap_eq (fiberIncl f) (fiberProj f)
    (fun k m _ => exists_mapHomotopyGroup_fiberIncl_eq f k m) n z hz

/-- The map of loop spectra followed by the inclusion of the loops in the homotopy fibre is
trivial on homotopy groups. -/
theorem homotopyGroupMap_loopMap_comp (v : X.loop.homotopyGroup n) :
    (fiberIncl f).homotopyGroupMap n ((loopMap f).homotopyGroupMap n v) = 1 :=
  homotopyGroupMap_comp_eq_one (loopMap f) (fiberIncl f)
    (fun k m _ => mapHomotopyGroup_loopMap_comp f k m) n v

/-- Exactness at `π_n (ΩY)`: an element of the homotopy group of the loops of the target with
trivial image in the homotopy fibre comes from the loops of the source. -/
theorem exists_homotopyGroupMap_loopMap_eq (w : Y.loop.homotopyGroup n)
    (hw : (fiberIncl f).homotopyGroupMap n w = 1) : ∃ v, (loopMap f).homotopyGroupMap n v = w :=
  exists_homotopyGroupMap_eq (loopMap f) (fiberIncl f)
    (fun k m _ => exists_mapHomotopyGroup_loopMap_eq f k m) n w hw

/-- The connecting homomorphism `π_{n+1} Y → π_n (fiber f)` of the long exact sequence of the
homotopy fibre: the isomorphism `π_{n+1} Y ≃ π_n (ΩY)` followed by the inclusion of the loops. -/
def fiberBoundary : Y.homotopyGroup (n + 1) →* (fiber f).homotopyGroup n :=
  ((fiberIncl f).homotopyGroupMap n).comp (Y.loopHomotopyGroupEquiv n).symm.toMonoidHom

/-- The connecting homomorphism followed by the projection of the homotopy fibre is trivial. -/
theorem homotopyGroupMap_fiberProj_fiberBoundary (w : Y.homotopyGroup (n + 1)) :
    (fiberProj f).homotopyGroupMap n (fiberBoundary f n w) = 1 :=
  homotopyGroupMap_fiberIncl_comp f n _

/-- Exactness at `π_n (fiber f)`: an element of the homotopy group of the homotopy fibre with
trivial projection is in the image of the connecting homomorphism. -/
theorem exists_fiberBoundary_eq (z : (fiber f).homotopyGroup n)
    (hz : (fiberProj f).homotopyGroupMap n z = 1) : ∃ w, fiberBoundary f n w = z := by
  obtain ⟨w, rfl⟩ := exists_homotopyGroupMap_fiberIncl_eq f n z hz
  exact ⟨Y.loopHomotopyGroupEquiv n w,
    congrArg ((fiberIncl f).homotopyGroupMap n) ((Y.loopHomotopyGroupEquiv n).symm_apply_apply w)⟩

/-- The map followed by the connecting homomorphism is trivial. -/
theorem fiberBoundary_homotopyGroupMap (v : X.homotopyGroup (n + 1)) :
    fiberBoundary f n (f.homotopyGroupMap (n + 1) v) = 1 := by
  obtain ⟨v, rfl⟩ := (X.loopHomotopyGroupEquiv n).surjective v
  rw [← loopHomotopyGroupEquiv_homotopyGroupMap]
  exact (congrArg ((fiberIncl f).homotopyGroupMap n)
    ((Y.loopHomotopyGroupEquiv n).symm_apply_apply _)).trans
      (homotopyGroupMap_loopMap_comp f n v)

/-- Exactness at `π_{n+1} Y`: an element of `π_{n+1} Y` that the connecting homomorphism sends
to the unit comes from `π_{n+1} X`. -/
theorem exists_homotopyGroupMap_eq_of_fiberBoundary (w : Y.homotopyGroup (n + 1))
    (hw : fiberBoundary f n w = 1) : ∃ v, f.homotopyGroupMap (n + 1) v = w := by
  obtain ⟨v, hv⟩ := exists_homotopyGroupMap_loopMap_eq f n _ hw
  refine ⟨X.loopHomotopyGroupEquiv n v, ?_⟩
  rw [← loopHomotopyGroupEquiv_homotopyGroupMap, hv]
  exact (Y.loopHomotopyGroupEquiv n).apply_symm_apply w

/-- A map of spectra is a weak equivalence if and only if all the homotopy groups of its
homotopy fibre are trivial. -/
theorem weakEquivalences_iff_fiber :
    weakEquivalences f ↔ ∀ (n : ℤ) (z : (fiber f).homotopyGroup n), z = 1 := by
  constructor
  · intro hf n z
    have hz : (fiberProj f).homotopyGroupMap n z = 1 :=
      (hf n).1 ((homotopyGroupMap_fiberProj_comp f n z).trans (map_one _).symm)
    obtain ⟨w, rfl⟩ := exists_fiberBoundary_eq f n z hz
    obtain ⟨v, rfl⟩ := (hf (n + 1)).2 w
    exact fiberBoundary_homotopyGroupMap f n v
  · intro h n
    constructor
    · refine (injective_iff_map_eq_one _).2 fun x hx => ?_
      obtain ⟨z, rfl⟩ := exists_homotopyGroupMap_fiberProj_eq f n x hx
      rw [h n z, map_one]
    · intro w
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
      exact exists_homotopyGroupMap_eq_of_fiberBoundary f m w (h m _)

section Naturality

variable {f} {X' Y' : SequentialSpectrum.{u}} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
  (h : f ≫ b = a ≫ f')

include h in
/-- The maps of loop spectra induced by a commutative square of maps of spectra form a
commutative square. -/
theorem loopMap_comp_loopMap : loopMap f ≫ loopMap b = loopMap a ≫ loopMap f' :=
  hom_ext fun n p => Path.ext (funext fun t => congrArg (fun φ : X ⟶ Y' => Hom.app φ n (p t)) h)

/-- The five lemma for homotopy fibres: the map of homotopy fibres induced by a commutative
square of maps of spectra whose two sides are weak equivalences is a weak equivalence. -/
theorem weakEquivalences_fiberMap (ha : weakEquivalences a) (hb : weakEquivalences b) :
    weakEquivalences (fiberMap a b h) := by
  have hla := (weakEquivalences_loopMap_iff a).2 ha
  have hlb := (weakEquivalences_loopMap_iff b).2 hb
  have hp (n : ℤ) (z : (fiber f).homotopyGroup n) :
      (fiberProj f').homotopyGroupMap n ((fiberMap a b h).homotopyGroupMap n z) =
        a.homotopyGroupMap n ((fiberProj f).homotopyGroupMap n z) := by
    rw [← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp, fiberMap_fiberProj]
  have hi (n : ℤ) (w : Y.loop.homotopyGroup n) :
      (fiberMap a b h).homotopyGroupMap n ((fiberIncl f).homotopyGroupMap n w) =
        (fiberIncl f').homotopyGroupMap n ((loopMap b).homotopyGroupMap n w) := by
    rw [← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp, fiberIncl_fiberMap]
  have hf (n : ℤ) (x : X.homotopyGroup n) :
      b.homotopyGroupMap n (f.homotopyGroupMap n x) =
        f'.homotopyGroupMap n (a.homotopyGroupMap n x) := by
    rw [← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp, h]
  have hl (n : ℤ) (v : X.loop.homotopyGroup n) :
      (loopMap b).homotopyGroupMap n ((loopMap f).homotopyGroupMap n v) =
        (loopMap f').homotopyGroupMap n ((loopMap a).homotopyGroupMap n v) := by
    rw [← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp, loopMap_comp_loopMap a b h]
  intro n
  constructor
  · refine (injective_iff_map_eq_one _).2 fun z hz => ?_
    have hz1 : (fiberProj f).homotopyGroupMap n z = 1 :=
      (ha n).1 (by rw [← hp, hz, map_one, map_one])
    obtain ⟨w, rfl⟩ := exists_homotopyGroupMap_fiberIncl_eq f n z hz1
    rw [hi] at hz
    obtain ⟨v', hv'⟩ := exists_homotopyGroupMap_loopMap_eq f' n _ hz
    obtain ⟨v, rfl⟩ := (hla n).2 v'
    rw [← hl] at hv'
    rw [← (hlb n).1 hv']
    exact homotopyGroupMap_loopMap_comp f n v
  · intro z'
    obtain ⟨x, hx⟩ := (ha n).2 ((fiberProj f').homotopyGroupMap n z')
    have hfx : f.homotopyGroupMap n x = 1 :=
      (hb n).1 (by rw [hf, hx, homotopyGroupMap_fiberProj_comp, map_one])
    obtain ⟨z, rfl⟩ := exists_homotopyGroupMap_fiberProj_eq f n x hfx
    have hq : (fiberProj f').homotopyGroupMap n
        (((fiberMap a b h).homotopyGroupMap n z)⁻¹ * z') = 1 := by
      rw [map_mul, map_inv, hp, hx, inv_mul_cancel]
    obtain ⟨w', hw'⟩ := exists_homotopyGroupMap_fiberIncl_eq f' n _ hq
    obtain ⟨w, rfl⟩ := (hlb n).2 w'
    refine ⟨z * (fiberIncl f).homotopyGroupMap n w, ?_⟩
    rw [map_mul, hi, hw', mul_inv_cancel_left]

end Naturality

end SequentialSpectrum
