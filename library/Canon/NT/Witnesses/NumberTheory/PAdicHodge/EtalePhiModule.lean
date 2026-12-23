import Canon.NumberTheory.PAdicHodge.EtalePhiModule
import Canon.NumberTheory.PAdicHodge.EtalePhiModule.Sanity

namespace NT.Witnesses.NumberTheory.PAdicHodge.EtalePhiModule

attribute [local instance] EtalePhiSanity.algebraWittZMod EtalePhiSanity.algebraWittL3

/-- `UnramifiedCohenLifts 3 W(F_3) F_3 F̄_3 (Frac W(F̄_3))` is inhabited. -/
theorem nonempty_unramifiedCohenLifts_zmod_three :
    Nonempty (UnramifiedCohenLifts 3 (WittVector 3 (ZMod 3)) (ZMod 3) EtalePhiSanity.Es3
      EtalePhiSanity.L3) :=
  ⟨EtalePhiSanity.unramifiedCohenLifts_zmod_three⟩

end NT.Witnesses.NumberTheory.PAdicHodge.EtalePhiModule
